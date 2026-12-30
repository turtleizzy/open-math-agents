import Mathlib

/-! A short rational approximation or a fine reduced mesh at each small multiple. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem payoff (z : 1 ≤ Z) (h : k ≤ Z) (ab : a < b) : k*Z^a ≤ Z^b := by
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right z ab

def Hit (x : ℝ) (Z i : ℕ) : Prop :=
  ∃ t : ℤ, (Z:ℝ)^6*|i*x-t| ≤ 1

def Quick (x : ℝ) (Z : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r ≤ Z^32 ∧ ∃ t : ℤ, (Z:ℝ)^80*|r*x-t| ≤ 1

structure Mesh (x : ℝ) (Z k : ℕ) (c : ℤ) : Prop where
  low : Z^22 < k
  high : k ≤ Z^80
  inv : IsCoprime c (k:ℤ)
  fine : (Z:ℝ)^80 * |k*x-c| ≤ 1

theorem fine_mesh (y : ℝ) (Z : ℕ) (z : 1 ≤ Z) :
    ∃ k : ℕ, ∃ c : ℤ, 0 < k ∧ k ≤ Z^80 ∧ IsCoprime c (k:ℤ) ∧
      (Z:ℝ)^80 * |k*y-c| ≤ 1 := by
  obtain ⟨q,e,h⟩ := Real.exists_rat_abs_sub_le_and_den_le y
    (show 0 < Z^80 by positivity)
  refine ⟨q.den,q.num,q.pos,h,?_,?_⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact q.reduced
  have u : (0:ℝ) < q.den := by exact_mod_cast q.pos
  rw [le_div_iff₀ (by positivity)] at e
  rw [Rat.cast_def] at e
  rw [show (q.den:ℝ)*y-q.num = (y-q.num/q.den)*q.den by field_simp,abs_mul,
    abs_of_pos u,mul_comm, mul_assoc, mul_comm (q.den:ℝ)]
  apply le_trans _ e
  gcongr
  push_cast
  linarith

theorem mesh (z : 1 ≤ Z) (no : ¬Quick x Z) (ps : 0 < s) (small : s ≤ Z^10) :
    ∃ k c, Mesh (s*x) Z k c := by
  obtain ⟨k,c,pk,h,co,d⟩ := fine_mesh (s*x) Z z
  refine ⟨k,c,?_,h,co,d⟩
  by_contra! a
  apply no
  refine ⟨k*s,by positivity,(Nat.mul_le_mul a small).trans_eq (pow_add _ _ _).symm,c,?_⟩
  simpa only [Nat.cast_mul,mul_assoc] using d

#print axioms mesh

end
end Patch

end ThreeCubesResearch.QC
