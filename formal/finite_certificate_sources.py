"""Emit kernel-checked block modules and the odd-grid interval theorem.

The generator writes Lean statements only. Each positive Boolean is proved by
Lean's kernel from the executable interval arithmetic and trigonometric bounds.
"""
import argparse
from pathlib import Path

BASE = Path(__file__).resolve().parent
PREFIX = """module
public import FiniteKappaNumbers
import all FiniteKappaNumbers
import all CircleInterval

public section
namespace CircleFiniteCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""


def sources(last, blocks):
    sizes = list(range(9, last + 1, 2))
    names = [f"FiniteKappaBlock{k + 1}" for k in range(blocks)]
    result = {
        "FiniteKappaSeven": PREFIX + "theorem passes_7 : passes 7 = true := by decide +kernel\n"
        + "\nend CircleFiniteCertificate\n"
    }
    for k, name in enumerate(names):
        declarations = [
            f"theorem passes_{n} : passes {n} = true := by decide +kernel\n"
            for n in sizes[k::blocks]
        ]
        result[name] = PREFIX + "".join(declarations) + "\nend CircleFiniteCertificate\n"
    names.insert(0, "FiniteKappaSeven")
    result["FiniteKappaRange"] = (
        "module\npublic import FiniteKappaCertificate\n"
        + "".join(f"public import {name}\n" for name in names)
        + """import Mathlib.Tactic

public section
open CircleFiniteMesh
namespace CircleFiniteCertificate

theorem finite_passes {n : ℕ} (hl : 7≤n) (hu : n≤LAST) (ho : Odd n) : passes n = true := by
  obtain ⟨k,hk⟩ := ho
  have hlo : 3≤k := by omega
  have hhi : k≤HALF := by omega
  subst n
  interval_cases k
""".replace("LAST", str(last)).replace("HALF", str(last // 2))
        + "".join(f"  · exact passes_{n}\n" for n in range(7, last + 1, 2))
        + f"""
theorem finite_mesh_rate_order {{n : ℕ}} (hl : 7≤n) (hu : n≤{last}) (ho : Odd n) :
    (0 < rate1 n (1/2) ∧ rate1 n (1/2) ≤ rate0 n (1/2)) ∧
    (0 < rate1 n 2 ∧ rate1 n 2 ≤ rate0 n 2) :=
  passes_rate_order (finite_passes hl hu ho)

/-- Signed paired coefficient, uniformly over the admissible label traces. -/
theorem finite_mixed_margin {{n : ℕ}} (hl : 7≤n) (hu : n≤{last}) (ho : Odd n)
    (slow : Trace n (1/2)) (fast : Trace n 2) : coefficient slow + 0.11684 < coefficient fast :=
  certified_margin (by omega) (finite_passes hl hu ho) slow fast

theorem finite_mixed_positive {{n : ℕ}} (hl : 7≤n) (hu : n≤{last}) (ho : Odd n)
    (slow : Trace n (1/2)) (fast : Trace n 2) : coefficient slow < coefficient fast := by
  linarith [finite_mixed_margin hl hu ho slow fast]

end CircleFiniteCertificate
"""
    )
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--last", type=int, default=99)
    cli.add_argument("--blocks", type=int, default=6)
    cli.add_argument("--check", action="store_true")
    opts = cli.parse_args()
    if opts.last < 9 or opts.last % 2 != 1 or not 1 <= opts.blocks <= len(range(9, opts.last + 1, 2)):
        cli.error("choose an odd upper bound of at least nine and a nonempty partition")
    for name, source in sources(opts.last, opts.blocks).items():
        path = BASE / (name + ".lean")
        if opts.check:
            if source != path.read_text():
                raise SystemExit(f"Source mismatch at {path}")
        else:
            path.write_text(source)
