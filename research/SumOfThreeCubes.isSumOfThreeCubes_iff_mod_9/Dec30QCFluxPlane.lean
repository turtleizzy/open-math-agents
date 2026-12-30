import Dec30QCFluxData

/-! An effective bound for integral points on moving planes near the rational flex. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

theorem homogeneous (l m z p q : ℚ) (hq : q≠0) :
    q^3*cubic l m z (p/q) 1=cubic l m z p q := by
  unfold cubic
  field_simp

theorem plane_point (x y z : ℚ) (hk : k≠0) (ht : t≠0)
    (hn : x^3+y^3+z^3=n) (he : x+l*(y+z)=t)
    (hu : c*(y-z)=2*k*t+c*m*(y+z)) :
    (k*t)^3*cubic l m (c/k) (c*(y+z)/(k*t)) 1=4*n*c^3 := by
  have h₁ : c/k*(k*t)=c*x+l*(c*(y+z)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hk,← he]
    ring
  have h₂ : c*y-c*z=2*(k*t)+m*(c*(y+z)) := by linear_combination hu
  rw [homogeneous _ _ _ _ _ (mul_ne_zero hk ht),
    plane _ _ _ _ _ _ _ _ h₁ (by ring : c*(y+z)=c*y+c*z) h₂,← hn]
  ring

theorem near_flex (f : Inputs l m r (T:ℚ))
    (hc : c∈ZQ) (hcn : c≠0) (hb : |c| ≤ T)
    (hi : k∈ZQ) (ht : t∈ZQ) (htn : t≠0) (hy : y∈ZQ) (hz : z∈ZQ)
    (hn : x^3+y^3+z^3=n) (hnb : |n| ≤ T) (hnc : ∀ w : ℚ, w^3≠n)
    (he : x+l*(y+z)=t) (hu : c*(y-z)=2*k*t+c*m*(y+z))
    (hs : |c*(y+z)| * (T:ℚ)^400 ≤ |k*t|) (hk : (T:ℚ)^20000000000 < |k|) :
    l=0 ∧ m=0 ∧ ∃ x : ℚ, n=2*x^3 := by
  have hp : 0 < (T:ℚ) := by linarith [f.big]
  have hk' := abs_pos.mp (lt_of_le_of_lt (by positivity) hk)
  have hq := mul_ne_zero hk' htn
  refine main (c:=c) (p:=c*(y+z)) (q:=k*t) (t:=t) f ?_ hnc hk
  refine ⟨hc,hcn,hb.trans f.grow,hnb.trans f.grow,hi,
    ZQ.mul_mem hc (ZQ.add_mem hy hz),ht,htn,rfl,?_,plane_point x y z hk' htn hn he hu⟩
  rw [abs_div,rad,← pow_mul]
  exact (div_le_div_iff₀ (abs_pos.mpr hq) (by positivity)).mpr (by rw [one_mul]; exact hs)

#print axioms homogeneous
#print axioms plane_point
#print axioms near_flex


end
end Flux

end ThreeCubesResearch.QC
