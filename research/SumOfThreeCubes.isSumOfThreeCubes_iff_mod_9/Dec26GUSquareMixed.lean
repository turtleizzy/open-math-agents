import Dec26GUSquareCusp

/-! Two systems of opposite signs in the square-index identity.
Use f = 3s for the application to signed integer cubes. -/
namespace ThreeCubesResearch.GUSquare

structure Mixed (f w u j l a b : ℤ) : Prop where
  cop : IsCoprime f w
  nz : u≠0
  main : f^2*j+w^3*l=8*u^3
  left : 4*u^2*a=f*j-w^2
  right : 4*u^2*b=f+w*l

namespace Mixed
variable {f w u j l a b s n : ℤ}

theorem sum (h : Mixed f w u j l a b) : f*a+w^2*b=2*u := by
  have nz := h.nz
  apply mul_left_cancel₀ (show 4*u^2≠0 by positivity)
  linear_combination f*h.left+w^2*h.right+h.main

theorem norm (h : Mixed f w u j l a b) :
    (f*a-u)^2+f*(a*b)*w^2=u^2 := by
  linear_combination f*a*h.sum

theorem output (h : Mixed f w u j l a b) :
    ∃ d : ℤ, 2*(f*a-u)*(a*b)+f*w*d=1 := by
  have d1 : f∣1-2*(f*a-u)*(a*b) := by
    apply (show IsCoprime f (w^2) from h.cop.pow_right).dvd_of_dvd_mul_left
    exact ⟨j-6*u*a^2+2*f*a^3,by linear_combination h.left-2*(f*a-u)*a*h.sum⟩
  have d2 : w∣1-2*(f*a-u)*(a*b) := by
    apply h.cop.symm.dvd_of_dvd_mul_left
    exact ⟨-l+6*u*w*b^2-2*w^3*b^3,by
      linear_combination -h.right-2*b*(f*a-w^2*b+u)*h.sum⟩
  obtain ⟨d,hd⟩ := h.cop.mul_dvd d1 d2
  exact ⟨d,by linear_combination -hd⟩

theorem chart (h : Mixed (3*s) w u j l a b) :
    ∃ d v : ℤ, let F := 4*(a*b)^3+3*s*d^2
               2*(3*s*a-u)*(a*b)+3*s*w*d=1 ∧
                 P s F u v=a*b ∧ D s F u v w=d ∧ T s F u v w=3*s*a-u ∧
                 value s F u v w=1 := by
  obtain ⟨d,e⟩ := h.output
  exact ⟨d,_,e,inverse rfl e h.norm⟩

theorem sound (h : Mixed (3*s) w u j l a b) (hF : 4*n=s^3+4*(a*b)^3+
    3*s*((1-2*(3*s*a-u)*(a*b))/(3*s*w))^2) (hs : s≠0) (hw : w≠0) :
    ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ IsCoprime (s^3-4*n) (2*z) := by
  obtain ⟨d,v,e,_,_,_,hv⟩ := h.chart
  have ed : (1-2*(3*s*a-u)*(a*b))/(3*s*w)=d := by
    rw [show 1-2*(3*s*a-u)*(a*b)=3*s*w*d by linear_combination -e]
    exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [ed] at hF
  apply GUSquare.sound (u:=u) (v:=v) (w:=w)
  rw [show 4*n-s^3=4*(a*b)^3+3*s*d^2 by linear_combination hF]
  exact hv

#print axioms chart
#print axioms sound
end Mixed
end ThreeCubesResearch.GUSquare
