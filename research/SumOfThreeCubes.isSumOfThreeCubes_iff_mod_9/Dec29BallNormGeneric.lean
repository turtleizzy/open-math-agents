import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Ring

/-! The cube obstruction on the residue field of the generic plane. -/
namespace ThreeCubesResearch.BallNorm

open Polynomial

variable {k : Type*} [Field k]

theorem generic_power {d : ℕ} {a : k} (ha : a≠0) {z : RatFunc k}
    (h : z^3=(RatFunc.C a * RatFunc.X * (RatFunc.X+1))^d) :
    3 ∣ d := by
  let p : k[X] := C a * X * (X+C 1)
  have hn : p≠0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) X_ne_zero)
    (X_add_C_ne_zero _)
  have hd : p.natDegree=2 := by
    dsimp [p]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha) X_ne_zero)
      (X_add_C_ne_zero _),natDegree_mul_X (C_ne_zero.mpr ha),natDegree_C,
      natDegree_X_add_C]
  let f := algebraMap k[X] (RatFunc k)
  have hm : f p = RatFunc.C a * RatFunc.X * (RatFunc.X+1) := by
    simp [f,p]
  rw [← hm] at h
  induction z using RatFunc.induction_on with
  | f u v hv =>
    have hv' : f v ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr hv
    have he : u^3 = p^d*v^3 := by
      apply RatFunc.algebraMap_injective k
      rw [div_pow] at h
      simpa [f] using (div_eq_iff (pow_ne_zero 3 hv')).mp h
    have hh := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero d hn) (pow_ne_zero 3 hv),
        natDegree_pow,natDegree_pow,natDegree_pow,hd] at hh
    omega

#print axioms generic_power

end ThreeCubesResearch.BallNorm
