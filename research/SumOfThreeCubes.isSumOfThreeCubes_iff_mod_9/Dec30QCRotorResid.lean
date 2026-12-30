import Dec30QCRotorEncode

/-! From a killed projection extract a small nonzero coefficient multiplying a fifth power. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


variable {t x y l : ℤ}

def factor (A : Vec) (i : Fin 3) : ℤ := 3*A 0^2*Block.coeff A i

theorem Pick.fifth (h : Pick A U B t x y) (a : Anchor n D A U B F)
    (e : cube A=n*D^3) (i : Fin 3) (d : (B:ℤ) ∣ l*Cost D A x y U) :
    (B:ℤ) ∣ l*t*(factor A i*(A-D • U) i^5) := by
  have j := h.kill a d
  have v : (B:ℤ) ∣ cube U-n := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans a.precise
  convert Block.eliminate rfl e a.plane v j i using 1 <;> try rfl
  unfold factor
  ring

theorem through {r s t l K : ℤ} (h : (B:ℤ) ∣ r-t*s) (d : (B:ℤ) ∣ l*t*K) :
    (B:ℤ) ∣ l*r*K := by
  rw [show l*r*K = l*(r-t*s)*K+l*t*K*s by ring]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) (dvd_mul_of_dvd_left d _)

theorem Pick.resid (h : Pick A U B t x y) (a : Anchor n D A U B F)
    (e : cube A=n*D^3) (i : Fin 3) (ht : t ≠ 0) (hl : 0 < l)
    (d : (B:ℤ) ∣ l*Cost D A x y U) :
    ∃ s : ℤ, s ≠ 0 ∧ (|s| ≤ |t| ∨ |s| ≤ l*max |x| |y|) ∧
      (B:ℤ) ∣ s*factor A i*(A-D • U) i^5 := by
  have k := h.fifth a e i d
  by_cases hx : x ≠ 0
  · refine ⟨l*x,mul_ne_zero hl.ne' hx,Or.inr ?_,?_⟩
    · rw [abs_mul,abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hl.le
    · rw [mul_assoc (l*x)]
      exact through h.left k
  by_cases hy : y ≠ 0
  · refine ⟨l*y,mul_ne_zero hl.ne' hy,Or.inr ?_,?_⟩
    · rw [abs_mul,abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hl.le
    · rw [mul_assoc (l*y)]
      exact through h.right k
  refine ⟨t,ht,Or.inl le_rfl,?_⟩
  rw [mul_assoc]
  simpa only [one_mul] using h.fifth a e i (l:=1) (by simp [Cost,not_ne_iff.mp hx,not_ne_iff.mp hy])

#print axioms Pick.resid

end
end Rotor

end ThreeCubesResearch.QC
