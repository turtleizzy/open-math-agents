import Dec30RNCount

/-! Second moments of the incidence tests over one prime field. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p


theorem pair_sum {u v : Plane p} (ne : u ≠ v) :
    ∑ w : Trip F, test w u * test w v = p := by
  have sub : u.1-v.1 ≠ 0 ∨ u.2-v.2 ≠ 0 := by
    by_contra! e
    exact ne (Prod.ext (sub_eq_zero.mp e.1) (sub_eq_zero.mp e.2))
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := F) (α₂ := F)]
  rw [← line_count _ _ 0 sub]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have eq (z : F) : val (x,y,z) u = 0 ↔ z = -(x*u.1+y*u.2) := by
    simp only [val]
    constructor <;> intro e <;> linear_combination e
  have eq' : val (x,y,-(x*u.1+y*u.2)) v=0 ↔
      (u.1-v.1)*x+(u.2-v.2)*y+0=0 := by
    simp only [val]
    constructor <;> intro e <;> linear_combination -e
  simp only [test, eq, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true,eq']

def score (w : Trip F) (u : Plane p) := (p:ℝ) * test w u - 1

theorem orthogonal (u v : Plane p) :
    ∑ w : Trip F, score w u * score w v ≤ if u = v then (p:ℝ)^4 else 0 := by
  have j : ∑ _ : Trip F, (1:ℝ) = (p:ℝ)^3 := by
    simp [Trip,Fintype.card_prod,ZMod.card]; ring
  simp only [score,sub_mul,mul_sub,one_mul,mul_one, sum_sub_distrib]
  simp_rw [show ∀ w : Trip F, (p:ℝ)*test w u*((p:ℝ)*test w v) =
    (p:ℝ)^2*(test w u*test w v) from fun _ => by ring]
  rw [← mul_sum, ← mul_sum, ← mul_sum,one_sum,one_sum,j]
  split
  · next e =>
      subst v
      have e (w : Trip F) : test w u * test w u=test w u := by
        unfold test
        split <;> simp
      simp_rw [e,one_sum]
      nlinarith [show (0:ℝ)≤(p:ℝ)^3 by positivity]
  · next e => rw [pair_sum e]; exact le_of_eq (by ring)

#print axioms pair_sum
#print axioms orthogonal

end
end ThreeCubesResearch.RN
