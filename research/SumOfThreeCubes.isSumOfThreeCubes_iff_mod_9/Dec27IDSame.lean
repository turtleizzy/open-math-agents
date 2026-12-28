import Mathlib

/-! Unrestricted rational parameters in the split-resolvent chord.
A cubic root test on the final triple determines the two scaled
integers t and k without an integrality hypothesis on the root gap. -/
namespace ThreeCubesResearch.ID.Same

variable {s w z a b t k : ℤ}

def Root (s w z a b : ℤ) : Prop := 3*s*a^3+3*z*a*b^2=w*b^3

theorem Root.square (h : Root s w z a b) (hc : IsCoprime a b) :
    b^2∣3*s := by
  apply hc.symm.pow_left.pow_right.dvd_of_dvd_mul_right (z:=a^3)
  unfold Root at h
  exact ⟨w*b-3*z*a,by linear_combination h⟩

theorem Root.lift (h : Root s w z a b) (hc : IsCoprime a b) (hb : b≠0) :
    ∃ t k : ℤ, 3*s=t*b^2 ∧ 3*z+t*a^2=b*k ∧ w=a*k := by
  obtain ⟨t,ht⟩ := h.square hc
  unfold Root at h
  have he : a*(3*z+t*a^2)=b*w := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hb)
    linear_combination h-a^3*ht
  obtain ⟨k,hk⟩ := hc.symm.dvd_of_dvd_mul_left (show b∣a*(3*z+t*a^2) from ⟨w,he⟩)
  refine ⟨t,k,by rw [ht,mul_comm],hk,?_⟩
  apply mul_left_cancel₀ hb
  linear_combination -he+a*hk

theorem root_of_lift (hs : 3*s=t*b^2) (hz : 3*z+t*a^2=b*k) (hw : w=a*k) :
    Root s w z a b := by
  unfold Root
  linear_combination a^3*hs+a*b^2*hz-b^3*hw

theorem level {n x y : ℤ} (hs : 3*(x+y)=t*b^2) (hz : 3*z+t*a^2=b*k)
    (hw : x-y=a*k) :
    x^3+y^3+z^3=n ↔ t^3*b^6+(b*k+2*t*a^2)^2*(4*b*k-t*a^2)=108*n := by
  have he : t^3*b^6+(b*k+2*t*a^2)^2*(4*b*k-t*a^2)=108*(x^3+y^3+z^3) := by
    have e : b*k=3*z+t*a^2 := hz.symm
    rw [mul_assoc 4 b k,e,show t^3*b^6=(t*b^2)^3 by ring,←hs]
    have hg : t*a^2*(3*z+t*a^2)^2=3*(x+y)*(x-y)^2 := by
      rw [hz,hs,hw]
      ring
    linear_combination 27*hg
  rw [he]
  exact (mul_right_inj' (by decide : (108:ℤ)≠0)).symm

#print axioms Root.square
#print axioms Root.lift
#print axioms root_of_lift
#print axioms level

end ThreeCubesResearch.ID.Same
