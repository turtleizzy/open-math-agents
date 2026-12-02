import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! A fixed signed pair sum gives an integral quadratic norm equation. At 114 two
of the three pair choices also give monic cubics irreducible modulo three. -/

namespace ThreeCubesResearch.PairSumResolvent114

open Polynomial

theorem quadratic_norm (x y z : ℤ) :
    let d := x+y
    let n := x^3+y^3+z^3
    (3*d*(x-y))^2-3*d*(4*n-d^3)= -12*d*z^3 := by dsimp; ring

theorem discriminant {x y z w : ℤ} (h : x-y=3*w) :
    let d := x+y
    let n := x^3+y^3+z^3
    (-4)*(d*z)^3-27*(d^2*w)^2=d^3*(d^3-4*n) := by
  have hx : x=y+3*w := by omega
  rw [hx]
  dsimp; ring

private theorem pair_eq (a b : ℤ) :
    (3:ZMod 27)*a=3*b ↔ (9:ℤ)∣a-b := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (3*(a-b)) 27
  push_cast at h
  rw [← sub_eq_zero, ← mul_sub]
  change (3:ZMod 27)*((a:ZMod 27) - b)=0 ↔ (9:ℤ)∣a-b
  rw [h]
  omega

/-- Exactly one of the three pairs has matching residues modulo nine. -/
theorem one_pair {x y z : ℤ} (eq : x^3+y^3+z^3=114) :
    ((9∣x-y) ∧ ¬9∣y-z ∧ ¬9∣z-x) ∨
    ((9∣y-z) ∧ ¬9∣z-x ∧ ¬9∣x-y) ∨
    ((9∣z-x) ∧ ¬9∣x-y ∧ ¬9∣y-z) := by
  have test : ∀ x y z : ZMod 27, x^3+y^3+z^3=114 →
      (3*x=3*y ∧ 3*y≠3*z ∧ 3*z≠3*x) ∨
      (3*y=3*z ∧ 3*z≠3*x ∧ 3*x≠3*y) ∨
      (3*z=3*x ∧ 3*x≠3*y ∧ 3*y≠3*z) := by decide +kernel
  have cast := congrArg (fun i:ℤ => (i:ZMod 27)) eq
  push_cast at cast
  rw [← pair_eq x y, ← pair_eq y z, ← pair_eq z x]
  exact test x y z cast

theorem no_root {x y z w : ℤ} (eq : x^3+y^3+z^3=114) (dw : x-y=3*w)
    (different : ¬9∣x-y) (t : ZMod 3) :
    t^3 + ((x+y:ℤ):ZMod 3)*z*t + ((x+y:ℤ):ZMod 3)^2*w ≠ 0 := by
  let red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) _
  have chk : ∀ a b c : ZMod 9, a^3+b^3+c^3=114 →
      red (a+b)*red c= -1 ∧ red (a+b)≠0 := by decide +kernel
  have cast := congrArg (fun i:ℤ => (i:ZMod 9)) eq
  push_cast at cast
  obtain ⟨s,un⟩ := chk x y z cast
  simp only [map_add,map_intCast] at s un
  have wn : ¬(3:ℤ)∣w := by omega
  have nz := (ZMod.intCast_zmod_eq_zero_iff_dvd w 3).not.mpr wn
  have test : ∀ t d w : ZMod 3, d≠0 → w≠0 → t^3+(-1)*t+d^2*w≠0 := by decide
  push_cast
  rw [s]
  exact test t (x+y) w un nz

/-- The monic cubic attached to an ordered pair and its remaining coordinate. -/
noncomputable def resolvent (d z w : ℤ) : ℤ[X] := X^3+C (d*z)*X+C (d^2*w)

theorem irreducible_rat {x y z w : ℤ} (eq : x^3+y^3+z^3=114) (dw : x-y=3*w)
    (different : ¬9∣x-y) :
    Irreducible ((resolvent (x+y) z w).map (Int.castRingHom ℚ)) := by
  let f := resolvent (x+y) z w
  have mon : f.Monic := by dsimp [f,resolvent]; monicity!
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) f mon
  let g := f.map (Int.castRingHom (ZMod 3))
  change Irreducible g
  have dg : g.natDegree = 3 := by
    simp [g,f,resolvent]
    compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [dg]; decide
  · intro t
    simpa [IsRoot,g,f,resolvent,mul_assoc] using no_root eq dw different t

#print axioms quadratic_norm
#print axioms discriminant
#print axioms one_pair
#print axioms no_root
#print axioms irreducible_rat
end ThreeCubesResearch.PairSumResolvent114
