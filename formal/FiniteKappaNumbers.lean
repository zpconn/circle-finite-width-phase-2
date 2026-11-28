module
public import CircleInterval
import all CircleInterval

/-! Executable rational tests for the finite polygon. Their analytic
interpretation is proved in FiniteKappaCertificate. -/
public section
open CircleInterval CircleInterval.Box
namespace CircleFiniteCertificate

@[expose] def sumBox (f : ℕ → Box) : ℕ → Box
  | 0 => ofNat 0
  | k+1 => (sumBox f k).add (f k)

@[expose] def angleBox (n i : ℕ) : Box := (((ofNat 2).mul piBox).div (ofNat n)).mul (ofNat i)

structure Node where
  delta : Box
  sd : Box
  c : Box
  s : Box
  deriving Repr

@[expose] def node (n i : ℕ) : Node :=
  let a := angleBox n (min i (n-i))
  let t := Box.sincos a
  ⟨a,t.1,t.2,if i ≤ n-i then t.1 else t.1.neg⟩

@[expose] def tanBox (n : ℕ) : Box :=
  let u := Box.sincos (piBox.div (ofNat n))
  u.1.div u.2

@[expose] def rowBox (t : Box) (x : Node) : Box :=
  (x.sd.add ((((ofNat 1).add t).mul (piBox.sub x.delta)).mul x.c)).div ((ofNat 2).mul piBox)

@[expose] def spectrum (n : ℕ) (g : ℕ → Node) (t : Box) : Box × Box :=
  ((sumBox (fun i => rowBox t (g i)) n).div (ofNat n),
   (sumBox (fun i => (rowBox t (g i)).mul (g i).c) n).div (ofNat n))

@[expose] def speedBox (n : ℕ) (x : Node) (tanB : Box) (d : Bool) : Box :=
  let sn := if d then x.s else x.s.neg
  (x.c.add ((sn.mul tanB).div (ofNat n))).div (ofNat 4)

@[expose] def HBox (a b : Box) := (ofNat 1).div (b.mul (a.add b))
@[expose] def JBox (b : Box) := (ofNat 1).div ((ofNat 2).mul (b.mul b))
@[expose] def magBox (c : Box) := c.abs.max (((ofNat 1).add c).abs)
@[expose] def faceBox (n : ℕ) (h j c v : Box) : Box :=
  let M := magBox c
  let threshold := M.div ((ofNat 2).mul (ofNat n))
  if threshold.lt v.abs then v.abs.mul (h.add (c.mul j))
  else
    let cost := ((((ofNat 4).mul (ofNat n)).mul v.abs).add M).mul (v.abs.add threshold) |>.mul j
    cost.neg.hull cost

@[expose] def factorBox (n : ℕ) (a t : Box) :=
  (((((ofNat 2).add t).div ((piBox.mul piBox).mul a)).mul t).mul t).div (((ofNat 2).mul piBox).mul (ofNat n))

/-- The positivity and ordering checks guard the use of the two exponential
time integrals. The unrestricted interval covers either failed guard. -/
@[expose] def copyBox (n : ℕ) (g : ℕ → Node) (t u : Box) : Box :=
  let ab := spectrum n g t
  let a := ab.1
  let b := ab.2
  if b.positive && b.lt a then
    let h := HBox a b
    let j := JBox b
    (factorBox n a t).mul (sumBox (fun i =>
      let x := g i
      (faceBox n h j x.c (speedBox n x u false)).add (faceBox n h j x.c (speedBox n x u true))) n)
  else .whole

@[expose] def passes (n : ℕ) : Bool :=
  let g := node n
  let u := tanBox n
  ((copyBox n g (ofRat (1/2)) u).add (ofRat (11684/100000))).lt (copyBox n g (ofNat 2) u)

end CircleFiniteCertificate
