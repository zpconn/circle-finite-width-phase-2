"""Verify the next-phase archive without rerunning production. Use --solvers for independent numerical checks."""

import argparse
import csv
import hashlib
from itertools import product
import math
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
NEXT = ROOT / "results-next"
BASE = ROOT / "results"
SEEN = set()
GRIDS = (3, 5, 7, 9, 11)
WIDTHS = tuple(2**j for j in (17, 19, 21, 23, 25))
RATES = (0.5, 2.0)
TARGETS = ("1+cos", "constant")
STOPS = ("primary", "tight")
LABELS = {
    "target",
    "stop",
    "model",
    "law",
    "test",
    "step",
    "tau",
    "width",
    "rate",
    "metric",
    "status",
    "section",
    "method",
    "quantity",
    "source",
    "component",
    "comparison",
    "selection",
    "indices",
    "filename",
    "sha256",
    "cohort",
    "scheme",
    "stage",
    "time",
    "compatible",
}
OPTIONAL_FIELDS = {
    "critical-tail-audit": {"replay_abs_difference"},
    "critical-tail-audit-refined": {"replay_abs_difference"},
    "critical-tail-audit-refinement-summary": {
        key + suffix
        for key in ("late_plus_grid", "actual_minus_prescribed", "frozen_total", "moving_remainder")
        for suffix in ("_lo", "_hi")
    },
    "n3-feedback-controls-summary": {"sd_ratio_lo", "sd_ratio_hi", "lo", "hi"},
    "n3-log-constant-check": {"log_divided_difference"},
    "n3-width-models": {"gamma", "gamma_lo", "gamma_hi"},
    "n3_event_comparison": {"event_128_minus_32"},
    "n3_event_multiface": {"indices"},
    "n3_step_ratios": {"lo", "hi"},
}
BRIDGE_LAWS = ("mirrored", "constant", "nonconstant", "constant_first", "full")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def near(a, b, atol=8e-11, rtol=2e-10):
    require(math.isclose(a, b, abs_tol=atol, rel_tol=rtol), f"{a} differs from {b}")


def read(path):
    with path.open(newline="") as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames and len(set(reader.fieldnames)) == len(reader.fieldnames), path)
        out = []
        for i, row in enumerate(reader, 2):
            data = {}
            for k, v in row.items():
                require(k is not None and v is not None, (path, i, "ragged row"))
                if v == "":
                    require(
                        path.parent != NEXT or k in OPTIONAL_FIELDS.get(path.stem, ()),
                        (path, i, k, "unexpected empty field"),
                    )
                    data[k] = ""
                    continue
                try:
                    val = float(v)
                except ValueError:
                    require(k in LABELS, (path, i, k, v))
                    val = v
                else:
                    require(math.isfinite(val), (path, i, k, v))
                data[k] = val
            out.append(data)
    require(out, (path, "empty file"))
    return out


def keyed(stem, columns, expected):
    path = NEXT / (stem + ".csv")
    data = read(path)
    SEEN.add(path)
    rows = {tuple(r[k] for k in columns): r for r in data}
    require(len(rows) == len(data), (path, "duplicate key"))
    if expected is not None:
        ex = set(expected)
        missing, extra = ex - rows.keys(), rows.keys() - ex
        require(
            not missing and not extra, (path, len(rows), len(ex), list(missing)[:3], list(extra)[:3])
        )
    return rows


def bridge():
    fields = ("n", "law", "level", "scramble")
    raw = keyed("gaussian-bridge", fields, product(GRIDS, BRIDGE_LAWS, (8, 10, 12), range(8)))
    fine = keyed("gaussian-bridge-refined", fields, product(GRIDS, BRIDGE_LAWS, (8,), range(4)))
    archived = {
        (r["n"], r["log_size"], r["scramble"]): r for r in read(BASE / "gaussian-kink-iid-refined.csv")
    }
    for data, h in ((raw, 0.0175), (fine, 0.00875)):
        for (n, law, level, seed), r in data.items():
            require(r["samples"] == (1 if law == "mirrored" else 2 ** (level + 1)), (n, law, level))
            near(r["h"], h)
            near(r["kappa"], r["fast_weighted"] - r["slow_weighted"])
            near(r["weight_change"], r["kappa"] - r["unweighted"])
            require(r["slow_contacts"] >= 0 and r["fast_contacts"] >= 0, (n, law, "contact"))
            if law == "full":
                require(r["ambiguous_draws"] == 0, (n, seed))
                if data is raw:
                    near(r["kappa"], archived[n, level, seed]["kappa"])
    model = keyed("gaussian-bridge-summary", ("n",), [(n,) for n in GRIDS])
    for (n,), r in model.items():
        near(r["lift"], r["ac_contribution"] + r["dc_contribution"])
        for field, law in (
            ("dc_only", "constant"),
            ("ac_only", "nonconstant"),
            ("dc_first", "constant_first"),
            ("full", "full"),
        ):
            near(r[field], sum(raw[n, law, 12, s]["kappa"] for s in range(8)) / 8)
        for k in ("slow", "fast"):
            near(r[k + "_contacts_ratio"], r[k + "_contacts_full"] / r[k + "_contacts_mirror"])
    data = keyed(
        "gaussian-bridge-contacts",
        ("n", "m", "seed", "h", "law", "tau"),
        [
            *product(GRIDS, (131072, 524288), range(24), (0.25,), ("full",), RATES),
            *product(GRIDS, (524288,), range(4), (0.0625,), ("mirrored", "full"), RATES),
        ],
    )
    for (n, m, s, h, law, tau), r in data.items():
        near(r["scaled_contacts"], r["contacts"] / math.sqrt(m))
        require(r["rms"] <= 1.01e-10 and 0 <= r["inward"] <= r["contacts"] <= n * m, (n, m, s, tau))
        require(0 <= r["final_flips"] <= r["contacts"], (n, m, s, tau))
    summary = keyed(
        "gaussian-bridge-contact-summary",
        ("n", "m", "h", "tau"),
        [
            (n, m, h, tau)
            for n, tau in product(GRIDS, RATES)
            for m, h in ((131072, 0.25), (524288, 0.25), (524288, 0.0625))
        ],
    )
    original = {
        (r["n"], r["m"], r["seed"], r["tau"]): r["ever_flipped_faces"] / math.sqrt(r["m"])
        for r in read(BASE / "1d/antisymmetric_runs.csv")
        if r["target"] == "1+cos"
    }
    for (n, m, h, tau), r in summary.items():
        ns = int(r["seeds"])
        require(ns == (24 if h == 0.25 else 4), (n, m, h, tau))
        a = sum(data[n, m, s, h, "full", tau]["scaled_contacts"] for s in range(ns)) / ns
        b = (
            sum(
                (
                    original[n, m, s, tau]
                    if h == 0.25
                    else data[n, m, s, h, "mirrored", tau]["scaled_contacts"]
                )
                for s in range(ns)
            )
            / ns
        )
        near(r["gap"], a - b)
        near(r["ratio"], a / b)
    softplus = keyed("gaussian-bridge-softplus", ("n",), [(n,) for n in (3, 5, 7)])
    for r in softplus.values():
        near(r["benchmark"], 1 / 32)
        require(r["benchmark_in_interval"] == int(r["ratio_lo"] <= 1 / 32 <= r["ratio_hi"]), r)
        require(r["zero_in_signed_interval"] == int(r["signed_lo"] <= 0 <= r["signed_hi"]), r)


def trajectory_table(name, widths, seeds, steps, targets, tol=1e-10, stops=STOPS):
    cols = ("n", "m", "seed", "step", "target", "tau", "stop")
    rows = keyed(name, cols, product((3,), widths, seeds, steps, targets, RATES, stops))
    for (n, m, s, h, target, tau, stop), r in rows.items():
        near(r["Y"], r["radial"] + r["tangent"])
        near(r["radial"], sum(r[f"radial_{i}"] for i in range(12)))
        err = [r[f"grid_error{i}"] for i in range(3)]
        near(r["rms"], math.sqrt(sum(v * v for v in err) / 3), 1e-12)
        near(r["terminal_projection"], r["Z"] * sum(err) / 3)
        near(
            r["adjusted"],
            math.sqrt(m) * (9 * (r["Y"] - r["Z"]) - r["linear_control"] - r["quadratic_control"])
            - r["flux"]
            + r["finite_center"],
            atol=1.0e-10,
        )
        if stop == "tight" and "primary" in stops:
            require(r["time"] >= rows[n, m, s, h, target, tau, "primary"]["time"], (m, s, h))
        bound = tol * (0.001 if stop == "tight" else 1.0)
        require(r["rms"] <= bound * 1.000001, (name, m, s, h, stop, r["rms"]))
        if "near_pairs" in r:
            require(
                0 <= r["near_pairs"] <= m / 2 and r["offset_pairs"] == 0 and r["cutoff"] > 0,
                (name, m, s),
            )
    return rows


def steps():
    raw = trajectory_table("n3_step_ladder", WIDTHS, range(24, 36), (1 / 64, 1 / 128, 1 / 256), TARGETS)
    trajectory_table("n3_step_substeps", (2**23, 2**25), range(24, 27), (1 / 512, 1 / 1024), ("1+cos",))
    cols = ("m", "seed", "step", "target", "tau")
    ref = keyed("n3_step_reference", cols, product((2**17,), range(24, 27), (1 / 256,), TARGETS, RATES))
    for (m, s, h, target, tau), r in ref.items():
        near(raw[3, m, s, h, target, tau, "primary"]["Y"], r["Y"], atol=1e-10)
        near(r["adjusted"], r["scaled_static_adjusted"] - r["flux"] + r["finite_center"])
    replay = keyed(
        "n3_step_replay",
        cols,
        [
            *ref,
            *product((2**23, 2**25), range(24, 36), (1 / 64,), TARGETS, RATES),
            *product((2**23,), range(24, 30), (1 / 256,), TARGETS, RATES),
        ],
    )
    for r in replay.values():
        require(abs(r["mean_diff"]) < 1e-11 and abs(r["adjusted_diff"]) < 1e-6, r)
    checked = keyed(
        "n3_step_check",
        ("m", "step", "tau", "target"),
        [
            (m, h, tau, target)
            for m, target in product((512, 8192, 131072), TARGETS)
            for h, tau in ((0.25, 0.5), (0.125, 2.0))
        ],
    )
    for r in checked.values():
        for k in ("max_parameter_error", "mean_error", "radial_error", "shell_error"):
            require(r[k] < 4e-12, (k, r[k]))
    widths = (*WIDTHS, "8M32M_intercept")
    metrics = (
        "coarse",
        "middle",
        "fine",
        "fine_minus_coarse",
        "fine_radial_coefficient",
        "first_increment",
        "second_increment",
        "first_order_departure",
        "linear_zero_minus_coarse",
        "linear_zero_step",
        "projection_correction_fine",
        "tight_minus_primary_coarse",
        "tight_minus_primary_fine",
        "tight_minus_primary_middle",
    )
    summary = keyed(
        "n3_step_summary",
        ("width", "target", "tau", "metric"),
        product(widths, TARGETS, (*RATES, "paired"), metrics),
    )
    for (m, target, tau, metric), r in summary.items():
        require(r["n_seeds"] == 12 and r["lo"] <= r["mean"] <= r["hi"], (m, target, tau, metric))
        if tau == "paired":
            near(
                r["mean"],
                summary[m, target, 2, metric]["mean"] - summary[m, target, 0.5, metric]["mean"],
                atol=1e-9,
            )
    keyed("n3_step_ratios", ("width", "target"), product(widths, TARGETS))

    substep = keyed(
        "n3_step_substep_summary",
        ("width", "metric"),
        product(
            (2**23, 2**25, "8M32M_intercept"),
            (
                "1_1024_minus_1_512",
                "1_1024_minus_1_64",
                "1_1024_minus_forecast",
                "1_512_minus_1_256",
                "linear_zero_minus_1_64",
            ),
        ),
    )
    for r in substep.values():
        require(r["n_seeds"] == 3 and r["lo"] <= r["mean"] <= r["hi"], r)


def events():
    cols = ("m", "seed", "step", "tau")
    original = keyed(
        "n3_event_finite",
        cols,
        product((2**17, 2**19, 2**23, 2**25), range(24, 27), (0.125, 0.0625, 0.03125), RATES),
    )
    fine = keyed(
        "n3_event_fine", cols, product((2**17, 2**23, 2**25), (24,), (0.015625, 0.0078125), RATES)
    )
    extra = keyed("n3_event_holdout", cols, product((2**23, 2**25), range(27, 36), (0.03125,), RATES))
    width_holdout = keyed(
        "n3-width-holdout-event", cols, product((2**25, 2**27), range(100, 106), (0.03125,), RATES)
    )
    stream_event = keyed(
        "n3-width-537m-event", cols, product((2**25, 2**27, 2**29), range(132, 138), (0.03125,), RATES)
    )
    for (m, s, h, tau), r in (original | fine | extra | width_holdout | stream_event).items():
        require(r["n"] == 3 and r["target"] == "1+cos" and r["release"] == 0, (m, s, tau))
        require(r["rms"] <= 1.01e-12 and r["time"] <= r["horizon"], (m, s, h, tau))
        near(r["motion_scaled"], 9 * math.sqrt(m) * (r["Y"] - r["Z_emp"]))
        near(r["projected_scaled"], r["motion_scaled"] + 9 * math.sqrt(m) * r["projection"], atol=3e-10)
        require(0 <= r["multiple_face_neurons"] <= r["distinct_face_neurons"] <= m, (m, s, h, tau))
    keyed("n3_event_comparison", ("m", "seed"), product((2**17, 2**19, 2**23, 2**25), range(24, 27)))

    hold = keyed("n3_event_holdout_analysis", ("seed",), [(s,) for s in range(24, 36)])
    for r in hold.values():
        near(r["event_correction"], 2 * r["correction_32m"] - r["correction_8m"])
        near(r["event_intercept"], r["old_intercept"] + r["event_correction"])
    audit = keyed(
        "n3_event_audit",
        ("m", "seed", "target", "tau", "release", "stop"),
        [
            (m, s, target, tau, rel, stop)
            for m, s, target, tau in product((2**19, 2**23, 2**25), (24, 25), TARGETS, RATES)
            for rel, stop in ((0, "primary"), (0, "continued"), (1, "primary"), (2, "primary"))
        ],
    )
    for (m, s, target, tau, rel, stop), r in audit.items():
        require(r["n"] == 3 and r["step"] == 1 / 32, (m, s, target, tau))
        require(0 <= r["multiple_face_neurons"] <= r["distinct_face_neurons"] <= m, (m, s, target, tau))
        for k in ("multi", "origin"):
            require(abs(r[k + "_signed"]) <= r[k + "_absolute"] + 1e-13, (k, r))

    multi = keyed(
        "n3_event_multiface",
        ("n", "target", "m", "seed", "tau"),
        product((3,), ("1+cos",), (2**23, 2**25), range(24, 36), RATES),
    )
    for k, r in multi.items():
        ids = r["indices"]
        parsed = [] if ids == "" else (str(ids).split() if isinstance(ids, str) else [ids])
        require(len(parsed) == len(set(parsed)) == r["selected_pairs"], k)
        require(all(0 <= float(i) < r["m"] / 2 and float(i).is_integer() for i in parsed), k)
        near(r["projected_pair_motion"] - r["pair_one_face_control"], r["uncontrolled_pair_motion"])
        require(abs(r["projected_pair_motion"]) <= r["absolute_pair_motion"] + 1e-12, k)

    audit_summary = keyed(
        "n3_event_audit_summary",
        ("m", "seed", "target"),
        product((2**19, 2**23, 2**25), (24, 25), TARGETS),
    )
    for r in audit_summary.values():
        require(abs(r["multi_motion"]) <= r["multi_absolute"] + 1e-11, r)
        require(abs(r["origin_motion"]) <= r["origin_absolute"] + 1e-11, r)
    multi_summary = keyed("n3_event_multiface_summary", ("seed",), [(s,) for s in range(24, 36)])
    for r in multi_summary.values():
        for k in ("motion", "one_face", "excess"):
            near(r[k + "_intercept"], 2 * r[k + "_32m"] - r[k + "_8m"])
        near(r["excess_intercept"], r["motion_intercept"] - r["one_face_intercept"])


def curvature():
    widths = tuple(2**i for i in (15, 17, 19, 21, 23))
    shared = range(24, 36)
    independent = range(1000, 1256)
    steps = (1 / 64, 1 / 128, 1 / 256)
    extra = trajectory_table("n3-curvature-step-extension", widths[:1], shared, steps, ("1+cos",))
    primary = trajectory_table("n3-curvature-independent", widths, independent, (1 / 128,), ("1+cos",))
    ladder = (
        keyed(
            "n3_step_ladder",
            ("n", "m", "seed", "step", "target", "tau", "stop"),
            product((3,), WIDTHS, shared, steps, TARGETS, RATES, STOPS),
        )
        | extra
    )
    labels = ("primary_estimator", "tight_minus_primary_stop", "h128_minus_h64", "h256_minus_h128")
    table = keyed("n3-curvature-summary", ("source", "start_m"), product(labels, widths[:3]))

    def contrast(rows, m, seed, h, stop):
        def pair(w):
            return (
                rows[3, w, seed, h, "1+cos", 2.0, stop]["adjusted"]
                - rows[3, w, seed, h, "1+cos", 0.5, stop]["adjusted"]
            )

        return pair(m) - 3 * pair(4 * m) + 2 * pair(16 * m)

    all_values = {}
    for (src, m), r in table.items():
        seeds = independent if src in labels[:2] else shared
        require((r["mid_m"], r["end_m"], r["seeds"]) == (4 * m, 16 * m, len(seeds)), (src, m))
        if src in labels[:2]:
            vals = [contrast(primary, m, s, 1 / 128, "tight") for s in seeds]
            if src == labels[1]:
                vals = [v - contrast(primary, m, s, 1 / 128, "primary") for s, v in zip(seeds, vals)]
        else:
            h = 1 / 128 if src == labels[2] else 1 / 256
            vals = [
                contrast(ladder, m, s, h, "tight") - contrast(ladder, m, s, 2 * h, "tight")
                for s in seeds
            ]
        near(r["D"], statistics.mean(vals))
        near(r["D_se"], statistics.stdev(vals) / math.sqrt(len(seeds)))
        near(r["max_abs_seed_D"], max(map(abs, vals)))
        scale = -2 * math.sqrt(m) / math.log(2)
        near(r["L"], r["D"] * scale)
        near(r["L_se"], -r["D_se"] * scale)
        if src == labels[0]:
            all_values[m] = [scale * v for v in vals]
    pairs = keyed(
        "n3-curvature-comparisons",
        ("start_m_first", "start_m_second"),
        [(i, j) for i in widths[:3] for j in widths[:3] if i < j],
    )
    for (i, j), r in pairs.items():
        diffs = [b - a for a, b in zip(all_values[i], all_values[j])]
        near(r["L_difference"], statistics.mean(diffs))
        near(r["correlation"], statistics.correlation(all_values[i], all_values[j]))
    joint = keyed("n3-curvature-joint", ("seeds", "triples"), [(256, 3)])[(256, 3)]
    means = [statistics.mean(vals) for vals in zip(*all_values.values())]
    near(joint["equal_L"], statistics.mean(means))
    near(joint["equal_L_se"], statistics.stdev(means) / 16)
    near(joint["F"], joint["T2"] * 253 / (3 * 255))
    require(joint["df1"] == 3 and joint["df2"] == 253 and joint["bootstrap_draws"] == 19999, joint)


def high_width():
    trajectory_table(
        "n3-width-2b", (2**27, 2**29, 2**31), range(196, 260), (1 / 256,), ("1+cos",), stops=("tight",)
    )


def width():
    trajectory_table("n3-width-independent", WIDTHS, range(36, 100), (1 / 128,), ("1+cos",))
    trajectory_table("n3-width-holdout", (2**23, 2**25, 2**27), range(100, 132), (1 / 128,), ("1+cos",))
    trajectory_table(
        "n3_step_stream_benchmark", (2**29,), (0,), (1 / 256,), ("1+cos",), stops=("tight",)
    )
    trajectory_table(
        "n3-width-537m",
        (2**25, 2**27, 2**29),
        range(132, 196),
        (1 / 256,),
        ("1+cos",),
        stops=("tight",),
    )
    stream = keyed(
        "n3_step_stream_check",
        ("m", "offset", "chunk", "target", "tau"),
        [
            (m, offset, chunk, t, tau)
            for m, offset, chunk, targets in (
                (131072, 0, 257, TARGETS),
                (131206, 1111, 1009, TARGETS),
                (2**23, 0, 50003, ("1+cos",)),
            )
            for t, tau in product(targets, RATES)
        ],
    )
    for k, r in stream.items():
        require(all(v < 1e-8 for c, v in r.items() if c.endswith("_error")), k)
    metrics = ("full", "radial", "tangent")
    extrap = ("h0_linear", "h128", "h256")
    cells = keyed("n3-width-means", ("metric", "step", "m"), product(metrics, extrap, WIDTHS))
    for m, h in product(WIDTHS, extrap):
        near(
            cells["full", h, m]["mean"],
            cells["radial", h, m]["mean"] + cells["tangent", h, m]["mean"],
            atol=2e-9,
        )
    labels = [
        (k, h, m, model)
        for k, h, m, model in product(
            metrics,
            extrap,
            WIDTHS[:-1],
            ("inverse_root", "quadratic", "free_power", "log_only", "log_linear", "annular_log"),
        )
        if 5 - WIDTHS.index(m) >= (3 if model in ("quadratic", "free_power", "log_linear") else 2)
    ]
    fits = keyed("n3-width-models", ("metric", "step", "min_m", "model"), labels)
    for (metric, h, m, model), r in fits.items():
        require(r["nwidth"] == 5 - WIDTHS.index(m), (metric, h, m, model))
    residuals = keyed(
        "n3-width-residuals",
        ("metric", "step", "min_m", "model", "m"),
        [(*row, m) for row in labels for m in WIDTHS if m >= row[2]],
    )
    for r in residuals.values():
        near(r["standardized"], r["resid"] / r["mean_se"])
    radial = keyed("n3-radial-log", ("target", "rate"), product(TARGETS, (*RATES, "paired")))
    for (target, rate), r in radial.items():
        near(r["sagitta"], r["bulk"] + r["face_sagitta"])
        near(r["total"], r["sagitta"] + r["tangent"])
    keyed(
        "n3-log-constant-check",
        ("order", "level", "rate"),
        product((16, 32, 48), range(14), (*RATES, "paired")),
    )

    forecast = keyed(
        "n3-134m-forecast-validation",
        ("model", "min_m"),
        [(row[-1], row[2]) for row in labels if row[0] == "full" and row[1] == "h128"],
    )
    for k, r in forecast.items():
        require(r["m"] == 2**27 and r["seeds"] == 32, k)
        near(r["difference"], r["observed"] - r["predicted"])
        require((r["compatible"] == "True") == (r["lo"] <= 0 <= r["hi"]), k)
    cohort = keyed("n3-cohort-contrast", ("metric",), [(i,) for i in metrics])
    for k, r in cohort.items():
        require(r["old_n"] == 12 and r["new_n"] == 64 and 0 <= r["perm_p"] <= 1, k)
        near(r["difference"], r["old"] - r["new"])
    for label, ns, ws in (("134m", 32, (2**23, 2**25, 2**27)), ("537m", 64, (2**25, 2**27, 2**29))):
        mods = (
            *[f"direct_{m}" for m in ws],
            "two_widths",
            "two_widths_annular",
            "three_widths_log_linear",
            "three_widths_quadratic",
        )
        keys = [
            (label, scheme, mod)
            for scheme, mod in product(("heun", "event_corrected"), mods)
            if not (
                label == "134m"
                and scheme == "event_corrected"
                and (mod.startswith("three_") or mod == f"direct_{ws[0]}")
            )
        ]
        results = keyed(f"n3-{label}-calibration", ("cohort", "scheme", "model"), keys)
        for (_, scheme, mod), r in results.items():
            require(r["seeds"] == ns and r["step"] == (1 / 128 if label == "134m" else 1 / 256), r)
            if mod == "two_widths":
                a = results[label, scheme, f"direct_{ws[-1]}"]["estimate"]
                b = results[label, scheme, f"direct_{ws[-2]}"]["estimate"]
                near(r["estimate"], 2 * a - b)
    shells = (
        (0.001, 24, 0.25),
        (0.01, 24, 0.25),
        (0.001, 48, 0.25),
        (0.001, 24, 0.125),
        (0.001, 64, 0.0625),
        (0.0003, 96, 0.03125),
    )
    shell = keyed(
        "n3-log-shell",
        ("radius", "band_order", "step", "target", "epsilon_over_radius", "rate"),
        [
            (radius, order, h, t, 0.04 / 2**k, rate)
            for radius, order, h in shells
            for t, k, rate in product(TARGETS, range(10), (*RATES, "paired"))
        ],
    )
    for k, r in shell.items():
        if k[-1] == "paired":
            near(
                r["shell_residue"],
                shell[(*k[:-1], 2.0)]["shell_residue"] - shell[(*k[:-1], 0.5)]["shell_residue"],
            )


def feedback():
    keyed("n3-feedback-controls-moments", ("seed", "m"), product(range(24, 132), WIDTHS))
    groups = {"original12": 12, "development64": 64, "validation32": 32}
    families = keyed(
        "n3-feedback-controls-families",
        ("cohort", "seed"),
        [
            (c, s)
            for c, ids in (
                ("original12", range(24, 36)),
                ("development64", range(36, 100)),
                ("validation32", range(100, 132)),
            )
            for s in ids
        ],
    )
    for k, r in families.items():
        near(r["full"], r["radial"] + r["controlled_tangent"], atol=1e-9)
    summary = keyed(
        "n3-feedback-controls-summary",
        ("cohort", "method"),
        product(groups, ("baseline", "tied_gram", "pooled_gram", "archived", "tied_gram_archived")),
    )
    for (c, method), r in summary.items():
        require(r["seeds"] == groups[c] and r["max_linear_reconstruction_error"] < 2e-13, (c, method))
        near(r["sd_ratio"], r["sd"] / summary[c, "baseline"]["sd"])
    partition = (
        "full",
        "radial",
        "controlled_tangent",
        "radius_lt_1over64",
        "radius_1over64_to_1over2",
        "radius_ge_1over2",
        *[f"radial_{i}" for i in range(12)],
    )
    delta = keyed("n3-feedback-controls-decomposition", ("component",), [(k,) for k in partition])
    for r in delta.values():
        near(r["difference"], r["original12"] - r["development64"])
    for k in ("original12", "development64", "difference"):
        near(delta["full",][k], delta["radial",][k] + delta["controlled_tangent",][k], atol=2e-9)


def predecessor(release=None):
    expected = {
        "width-runs": 3216,
        "width-refinement": 90,
        "control-runs": 640,
        "width-summary": 30,
        "width-trends": 5,
        "width-local-exponents": 25,
        "control-summary": 18,
    }
    rows = keyed("predecessor-replay", ("filename",), [(stem + ".csv",) for stem in expected])
    for (name,), r in rows.items():
        require(r["rows"] == expected[Path(name).stem] and len(r["sha256"]) == 64, name)
        if release:
            require(
                hashlib.sha256((release / "layer-rates" / name).read_bytes()).hexdigest()
                == r["sha256"],
                name,
            )
    require(
        rows["width-runs.csv",]["sha256"]
        == "94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7",
        "predecessor width sweep",
    )


def threshold():
    cases = keyed(
        "threshold-necessity", ("ratio",), [(c,) for c in (0.01, 0.1, 0.5, 2, 8, 32, 128, 1024, 65536)]
    )
    for (c,), r in cases.items():
        near(r["paired"], r["fast"] - r["slow"])
        near(r["resolved_face"], 0.539304308606 / math.sqrt(c))
        require(r["scrambles"] == 12 and r["samples_per_scramble"] == 32768, c)
    rows = keyed(
        "threshold-prescribed",
        ("n", "ratio", "tau", "scramble"),
        product((21, 81, 255), (8,), RATES, range(8)),
    )
    for key, r in rows.items():
        require(r["step"] == 0.0625 and r["time"] == 48 and r["point_pairs"] == 2048, key)


def critical_tail():
    grids = (5, 7, 9, 11, 15, 19, 21)
    stages = (4, 12, 28, 60, 124, 252)
    modes = ("target", "even_high", "odd_high")
    refs = {(r["n"], r["ratio"], r["seed"]): r for r in read(BASE / "threshold-critical.csv")}
    groups = {}
    for name, ns, seeds, h in (("", grids, 32, 0.25), ("-refined", (5, 11, 21), 4, 0.0625)):
        raw = keyed("critical-tail-audit" + name, ("n", "ratio", "seed", "tau", "stage"), None)
        expected = set()
        pairs = {}
        for n, ratio, seed in product(ns, (2, 8, 32), range(seeds)):
            family = n, ratio, seed
            ref = refs[family]
            for tau, speed in zip(RATES, ("slow", "fast")):
                key = (*family, tau)
                stop = raw[(*key, "stop")]
                if name == "":
                    near(stop["time"], h * ref["updates_" + speed])
                    near(stop["Y"], ref["Y_" + speed], atol=1e-9)
                    near(stop["rms"], ref["rms_" + speed], atol=1e-9)
                    require(stop["replay_abs_difference"] <= 1e-9, key)
                expected.add((*key, "stop"))
                for i, t in enumerate(stages):
                    if t <= stop["time"]:
                        expected.add((*key, i))
            common = [
                s
                for s in range(len(stages))
                if (*family, 0.5, s) in expected and (*family, 2.0, s) in expected
            ]
            slow_stop, fast_stop = (raw[(*family, tau, "stop")] for tau in RATES)
            for stage in (*common, "stop"):
                slow, fast = (raw[(*family, tau, stage)] for tau in RATES)

                def difference(field):
                    return slow[field] - fast[field]

                alias = difference("alias")
                grid_end = slow_stop["grid_error_n2"] - fast_stop["grid_error_n2"]
                late = slow_stop["alias"] - fast_stop["alias"] - alias
                frozen = sum(difference("frozen_future_" + k) for k in modes)
                shortfall = slow["alpha_limit"] - n * n * (slow_stop["Y"] - fast_stop["Y"])
                near(shortfall, slow["alpha_limit"] - alias - late - grid_end, atol=2e-9)
                if not name:
                    near(shortfall, ref["shortfall"], atol=2e-9)
                pairs[(*family, stage)] = dict(
                    actual_minus_prescribed=alias - difference("prescribed_alias"),
                    late_alias=late,
                    grid_terminal=grid_end,
                    paired_shortfall=shortfall,
                    late_plus_grid=late + grid_end,
                    frozen_total=frozen,
                    moving_remainder=late - frozen - difference("frozen_terminal_adjustment"),
                )
        require(raw.keys() == expected, (name, "critical observation stages"))
        for (n, ratio, seed, tau, stage), r in raw.items():
            require(
                r["m"] == n * n * ratio
                and r["h"] == h
                and 0 <= r["prescribed_time"] <= r["time"] <= r["H"],
                r,
            )
            if stage != "stop":
                near(r["time"], stages[int(stage)])
            near(sum(r["rms_" + k] ** 2 for k in modes), r["rms"] ** 2, atol=3e-13)
            near(r["alias"], n * n * (r["Y"] - 1) - r["grid_error_n2"], atol=1e-9)
            require(
                abs(r["alias_identity_error"]) < 1e-9
                and 0 <= r["gram_rank"] <= n
                and r["prescribed_tail_bound"] >= 0,
                r,
            )
            require((r["replay_abs_difference"] != "") == (not name and stage == "stop"), r)
        groups[name] = pairs
    for name, cohort in groups.items():
        by_stage = {}
        for (n, ratio, seed, stage), r in cohort.items():
            if name:
                old = groups[""][n, ratio, seed, stage]
                r = {k: v - old[k] for k, v in r.items()}
            by_stage.setdefault((n, ratio, stage), []).append(r)
        stem = "critical-tail-audit-" + ("refinement-" if name else "") + "summary"
        summary = keyed(stem, ("n", "ratio", "stage"), by_stage)
        for key, r in summary.items():
            data = by_stage[key]
            require(r["seeds"] == len(data), key)
            for k in data[0].keys() & r.keys():
                near(r[k], sum(row[k] for row in data) / len(data), atol=1e-9)
                if k + "_lo" in r:
                    if len(data) == 1:
                        require(r[k + "_lo"] == r[k + "_hi"] == "", (key, k))
                    else:
                        require(r[k + "_lo"] <= r[k] <= r[k + "_hi"], (key, k))


def solver_checks():
    with tempfile.TemporaryDirectory() as work:
        temp = Path(work)

        def run(*args):
            subprocess.run(list(map(str, args)), check=True, cwd=ROOT)

        def shared(stem):
            target = temp / (stem + ".so")
            run("g++", "-O3", "-std=c++17", "-shared", "-fPIC", stem + ".cpp", "-o", target)
            return target

        bridge_lib = shared("gaussian_bridge")
        flow = shared("relu_flow")
        fast = shared("n3_step_solver")
        event = shared("n3_event")
        stream = shared("n3_step_stream")
        tail = shared("critical-tail-audit")
        run(sys.executable, "critical-tail-audit-check.py", "--library", tail)
        controls = shared("n3-feedback-controls")
        run(sys.executable, "n3-feedback-controls.py", "--library", controls, "--check")
        run(sys.executable, "gaussian_bridge_check.py", "--library", bridge_lib)
        run(
            sys.executable,
            "n3_step_check.py",
            "--library",
            fast,
            "--reference",
            flow,
            "--output",
            temp / "step.csv",
        )
        run(
            sys.executable,
            "n3_step_stream_check.py",
            "--library",
            stream,
            "--output",
            temp / "stream.csv",
        )
        run(sys.executable, "n3_event_check.py", "--library", event)
        run("g++", "-O3", "-std=c++17", "n3_event_origin_check.cpp", "-o", temp / "origin")
        run(temp / "origin")
        print("Independent next-phase solver checks passed.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sections = dict(
        bridge=bridge,
        steps=steps,
        events=events,
        width=width,
        high_width=high_width,
        curvature=curvature,
        threshold=threshold,
        critical=critical_tail,
        feedback=feedback,
        predecessor=predecessor,
    )
    p.add_argument("--section", choices=sections)
    variants = p.add_mutually_exclusive_group()
    variants.add_argument("--write-inventory", action="store_true")
    variants.add_argument(
        "--replication", action="store_true", help="skip byte comparison on regenerated data"
    )
    p.add_argument(
        "--solvers", action="store_true", help="compile and check the independent numerical solvers"
    )
    p.add_argument(
        "--release", type=Path, help="also compare all seven predecessor file hashes to this checkout"
    )
    a = p.parse_args()
    if a.section and a.write_inventory:
        p.error("full design is required to create the inventory")
    for label, check in sections.items():
        if a.section is None or a.section == label:
            check(a.release) if label == "predecessor" else check()
            print(f"{label} numeric designs and identities passed", flush=True)
    if a.solvers:
        solver_checks()
    if not a.section:
        files = set(NEXT.iterdir())
        require(files == SEEN, ("unregistered/missing data", files - SEEN, SEEN - files))
        manifest = ROOT / "archive-next.sha256"
        hashes = "".join(
            f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(ROOT)}\n"
            for f in sorted(files)
        )
        if a.write_inventory:
            manifest.write_text(hashes)
        elif not a.replication:
            require(manifest.read_text() == hashes, "next-phase artifact hash mismatch")
        print(f"Verified {len(files)} next-phase numerical files.")
