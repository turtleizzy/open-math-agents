import Dec30QCTrigonal

/-! Algebraic certificates for the nonzero constant fibers of the pair sum. -/
namespace ThreeCubesResearch.QC

namespace Pole

variable {K : Type*} [Field K]

def fiber (a l g : K) : K :=
  a^2*(l-1)^3 - a*(4*l^2+10*l+13)*g^3 + (4*l+5)*g^6 - 27*a*g^4*(l+1)

set_option maxHeartbeats 1200000

theorem scale {n z g s : K} (hn : n ≠ 0) (hs : s ≠ 0) :
    s*delta n z g - 27*g^4*n*(n+z^3) = s^7*n*fiber (n/s^3) (z^3/n) (g/s) := by
  unfold fiber delta
  field_simp
  ring

theorem cubic {a : K} (ha : a ≠ 0) (u v g : K) :
    fiber a (2*g^3/a+u*g^2+v*g+1) g =
      a*(a*v^3-27)*g^3 +
      3*a*(a*u*v^2-6*v-18)*g^4 +
      a*(3*a*u^2*v-18*u+2*v^2-27*v)*g^5 +
      (a^2*u^3+4*a*u*v-27*a*u-27)*g^6 +
      2*(a*u^2-27)*g^7 := by
  unfold fiber
  field_simp
  ring

theorem impossible [CharZero K] {a u v : K}
    (h₃ : a*v^3-27=0) (h₄ : a*u*v^2-6*v-18=0)
    (h₆ : a^2*u^3+4*a*u*v-27*a*u-27=0) (h₇ : a*u^2-27=0) : False := by
  have hf : 4*a*u*v-27=0 := by linear_combination h₆-a*u*h₇
  have h : -(5832:K)=0 := by
    linear_combination (4*a*u*v+27)*v*hf - 16*a*v^3*h₇ - 432*h₃ + 243*(4*h₄-v*hf)
  norm_num at h

def branch (a g : K) : K := 5*g^6-27*a*g^4-13*a*g^3-a^2

def first (a g : K) : K := 30*g^5-108*a*g^3-39*a*g^2

def second (a g : K) : K := 150*g^4-324*a*g^2-78*a*g

theorem branch_eq (a g : K) : fiber a 0 g = branch a g := by
  unfold fiber branch
  ring

theorem repeated [CharZero K] {a g : K} (ha : a ≠ 0) (h₀ : branch a g=0) (h₁ : first a g=0) :
    ((g= -1/2 ∧ a=1/4) ∨ (g= -7/12 ∧ a=1715/6912)) ∧ second a g ≠ 0 := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 ha) (by unfold branch at h₀;linear_combination -h₀)
  have hx : 3*g^2*(10*g^3-a*(36*g+13))=0 := by
    unfold first at h₁
    linear_combination h₁
  have hy := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hg))
  have he : 135*g^6*((2*g+1)*(12*g+7))=0 := by
    unfold branch at h₀
    linear_combination (36*a*g+13*a+972*g^5+819*g^4+179*g^3)*hy-(36*g+13)^2*h₀
  have hh := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hg))
  rcases mul_eq_zero.mp hh with h|h
  · have hx' : g= -1/2 := by linear_combination h/2
    rw [hx'] at hy
    have hu : a=1/4 := by linear_combination hy/5
    exact ⟨Or.inl ⟨hx',hu⟩, by rw [hx',hu];norm_num [second]⟩
  have hx' : g= -7/12 := by linear_combination h/12
  rw [hx'] at hy
  have hu : a=1715/6912 := by linear_combination hy/8
  exact ⟨Or.inr ⟨hx',hu⟩, by rw [hx',hu];norm_num [second]⟩

#print axioms scale
#print axioms cubic
#print axioms impossible
#print axioms branch_eq
#print axioms repeated

end Pole

end ThreeCubesResearch.QC
