import Dec28EBRamPrime

/-! Two exact steps of divisibility for the ramified cubic norm. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

variable {R : Type*} [CommRing R] [IsDomain R]
variable {p k a b c q : R}

def mixed (p k a b c : R) := p*a^3-k*b^3+k^2*p^2*c^3-k*p^3*a*b*c

theorem mixed_cancel (h : Prime p) (j : ¬p∣k) (e : mixed p k a b c=p^3*q) :
    ∃ x y z, a=p*x ∧ b=p*y ∧ c=p*z ∧ mixed p k x y z=q := by
  unfold mixed at e
  have m : p∣k*b^3 := by
    refine ⟨a^3+k^2*p*c^3-k*p^2*a*b*c-p^2*q,?_⟩
    linear_combination -e
  obtain ⟨y,rfl⟩ := h.dvd_of_dvd_pow ((h.dvd_or_dvd m).resolve_left j)
  have m : p∣a^3 := by
    refine ⟨k*p*y^3-k^2*c^3+k*p^2*a*y*c+p*q,?_⟩
    apply mul_left_cancel₀ h.ne_zero
    linear_combination e
  obtain ⟨x,rfl⟩ := h.dvd_of_dvd_pow m
  have m : p∣k^2*c^3 := by
    refine ⟨-p*x^3+k*y^3+k*p^2*x*y*c+q,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 h.ne_zero)
    linear_combination e
  have j' : ¬p∣k^2 := fun a => j (h.dvd_of_dvd_pow a)
  obtain ⟨z,rfl⟩ := h.dvd_of_dvd_pow ((h.dvd_or_dvd m).resolve_left j')
  refine ⟨x,y,z,rfl,rfl,rfl,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 h.ne_zero)
  unfold mixed
  linear_combination e

theorem pure_cancel (h : Prime p) (j : ¬p∣k) (u : p^2 = -3)
    (e : N (3*k) (⟨a,b,c⟩ : Vec R)=81*q) :
    ∃ X : Vec R, (⟨a,b,c⟩ : Vec R)=sc 3 X := by
  have r : a^3-k*p^2*b^3+k^2*p^4*c^3-k*p^4*a*b*c=p^8*q := by
    rw [show p^4=9 by rw [show p^4=(p^2)^2 by ring,u];ring,
      show p^8=81 by rw [show p^8=(p^2)^4 by ring,u];ring,u]
    simp only [N] at e
    linear_combination e
  have m : p∣a^3 :=
    ⟨k*p*b^3-k^2*p^3*c^3+k*p^3*a*b*c+p^7*q,by linear_combination r⟩
  obtain ⟨x,rfl⟩ := h.dvd_of_dvd_pow m
  have w : mixed p k x b c=p^3*(p^3*q) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.ne_zero)
    unfold mixed
    linear_combination r
  obtain ⟨x₁,b₁,c₁,rfl,rfl,rfl,w₁⟩ := mixed_cancel h j w
  obtain ⟨x₂,b₂,c₂,rfl,rfl,rfl,_⟩ := mixed_cancel h j w₁
  exact ⟨⟨-p*x₂,-b₂,-c₂⟩,by apply Vec.ext <;> simp only [sc] <;>
    first | linear_combination p*x₂*u | linear_combination b₂*u | linear_combination c₂*u⟩

#print axioms mixed_cancel
#print axioms pure_cancel

end ThreeCubesResearch.FixedGrid
