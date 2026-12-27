import Dec27TurnLift

/-! A quadratic trace with seven prescribed fibres on which the parameter
is a cube. These are exactly the bad directions for a diagonal cubic. -/

namespace ThreeCubesResearch.SixthPlane

variable {K : Type*} [Field K]

theorem trace_root {t y k : K} (h : t^2-(y^3-3*k*y)*t+k^3=0) :
    ∃ a : K, a^3=t := by
  by_cases he : y^2-k=0
  · have e : k=y^2 := by linear_combination -he
    rw [e] at h
    have q : (t+y^3)^2=0 := by linear_combination h
    have l : t+y^3=0 := eq_zero_of_pow_eq_zero q
    exact ⟨-y,by linear_combination -l⟩
  · refine ⟨(t+k*y)/(y^2-k),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ he)]
    linear_combination (t+y^3)*h

def dickson {R : Type*} [CommRing R] (y : R) : R := y^3-3*(-114)*y

theorem lift_third {r : K} (e : r^3=1) : ∃ y : K, dickson y=2268*r := by
  have q : (r-1)*(r^2+r+1)=0 := by linear_combination e
  rcases mul_eq_zero.mp q with h|h
  · refine ⟨6,?_⟩
    unfold dickson
    linear_combination -2268*h
  · refine ⟨12+18*r,?_⟩
    unfold dickson
    linear_combination (5832*r+5832)*h

theorem lift_sixth {r : K} (e : r^6=1) :
    ∃ y : K, dickson y=2268*r := by
  have q : (r^3-1)*((-r)^3-1)=0 := by linear_combination -e
  rcases mul_eq_zero.mp q with h|h
  · exact lift_third (sub_eq_zero.mp h)
  · obtain ⟨y,hy⟩ := lift_third (sub_eq_zero.mp h)
    refine ⟨-y,?_⟩
    unfold dickson at *
    linear_combination -hy

def den {R : Type*} [CommRing R] (t : R) : R := 1+(-114)^3*t^2
def num {R : Type*} [CommRing R] (t : R) : R := 2268*t

theorem split {t : K} (h : den t=0 ∨ (den t)^6=(num t)^6) :
    ∃ a : K, a^3=t := by
  obtain ⟨y,hy⟩ : ∃ y : K, den t=dickson y*t := by
    by_cases hn : num t=0
    · have hz : den t=0 := h.elim id fun e =>
        eq_zero_of_pow_eq_zero (e.trans (by rw [hn];ring))
      exact ⟨0,by rw [hz];unfold dickson;ring⟩
    rcases h with e|e
    · exact ⟨0,by rw [e];unfold dickson;ring⟩
    · obtain ⟨y,hy⟩ := lift_sixth (r:=den t/num t)
        (by rw [div_pow,e,div_self (pow_ne_zero _ hn)])
      refine ⟨y,?_⟩
      rw [hy,mul_right_comm,show 2268*t=num t from rfl,mul_div_cancel₀ _ hn]
  have ht : t≠0 := by intro e;simp [e,den] at hy
  obtain ⟨a,ha⟩ := trace_root (t:=t⁻¹) (k:=-114) (y:=y) (by
    unfold den dickson at hy
    field_simp
    linear_combination hy)
  exact ⟨a⁻¹,by rw [inv_pow,ha,inv_inv]⟩

end ThreeCubesResearch.SixthPlane
