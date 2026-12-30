import Dec30QCSftShift
import Dec30QCSftProgress

/-! The shifted companion condition can be met at every admissible level modulo every modulus. -/
namespace ThreeCubesResearch.QC

namespace Sft

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv ThreeCubesResearch.QC.Frm

variable {n c x y z s t k : ℤ} {A B : Vec ℤ}

def Share (n x y z : ℤ) : Prop :=
  ∃ c A B, Proj.Factor n c x y z A B ∧ Entry n 0 c x z A B ∧
    ∃ w, Entry n 1 c (x+3*(y+z)) w A (along n A B 3)

theorem share_iff (hn : ¬∃ i : ℤ, i^3=n) (hx : x ≠ 0) (hr : x+3*(y+z) ≠ 0) :
    Share n x y z ↔ x^3+y^3+z^3=n ∧ x+2*(y+z) ∣ (x+y)*(x+z) := by
  constructor
  · rintro ⟨c,A,B,f,h,p⟩
    exact ⟨by simpa [form] using (at_factor hn hx f).mp h,(transfer hn hx hr f h).mp p⟩
  rintro ⟨g,d⟩
  obtain ⟨c,A,B,f⟩ := Proj.factor hn g
  have h : Entry n 0 c x z A B := (at_factor hn hx f).mpr (by simpa [form] using g)
  exact ⟨c,A,B,f,h,(transfer hn hx hr f h).mpr d⟩

theorem companion (k t s : ℤ) :
    form 1 (t+s) ((1+2*k-k^2)*t-(3*k+1)*s)
      (s-((1+2*k-k^2)*t-(3*k+1)*s)) = G k t s := by
  simp only [form,norm_formula,beta,G]
  ring

theorem shared (h : ¬∃ i : ℤ, i^3=G k t s) (hs : 0 < s) (ht : 2*s < t) :
    Share (G k t s) (t-2*s) ((k-1)*t+2*s) ((1-k)*t-s) := by
  have e : (k-1)*t+2*s+((1-k)*t-s)=s := by ring
  apply (share_iff h (by omega) (by rw [e]; omega)).mpr
  refine ⟨(formula ..).symm,dvd_mul_of_dvd_left ?_ _⟩
  rw [e]
  exact ⟨k,by ring⟩

theorem Rich.neighbors (h : Rich k n) (M : ℕ) (hm : M ≠ 0) (L : ℕ) :
    ∃ m x y z : ℤ, (L:ℤ)^3 < m ∧ m ≡ n [ZMOD (M:ℤ)] ∧ (¬∃ i : ℤ, i^3=m) ∧
      (L:ℤ) < x ∧ (L:ℤ) < y+z ∧ x+y=k*(x+2*(y+z)) ∧ Share m x y z := by
  obtain ⟨t,s,l,r,e,f,g⟩ := h M hm L
  have d : (k-1)*t+2*s+((1-k)*t-s)=s := by ring
  exact ⟨_,_,_,_,e,f,g,by omega,by rw [d]; exact l,by ring,shared g (by omega) (by omega)⟩

#print axioms share_iff
#print axioms companion
#print axioms shared
#print axioms Rich.neighbors

end Sft

end ThreeCubesResearch.QC
