import Dec28EBCoordinates

namespace ThreeCubesResearch.BinaryContact

/-- Three integer forms in the primitive slope. -/
def h6 (p q : ℤ) := 8*p^6+q^6
def left4 (p q x z : ℤ) := q*(2*p^3-q^3)*x-p*(4*p^3+q^3)*z
def right4 (p q x z : ℤ) := q*(8*p^3-q^3)*x-4*p*(p^3+q^3)*z

theorem eliminate {A B H n q a d : ℚ} (q0 : q≠0)
    (h : n*(1-d)*q^6=a^3*H) (u : q^2*A = -a*H) (v : q^2*B = -a*H*(1-d)) :
    A^4+n*H^2*B=0 := by
  have r : B=A*(1-d) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 q0)
    rw [v,←mul_assoc,u]
  have l : A^3 = -n*(1-d)*H^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 q0)
    rw [show q^6*A^3=(q^2*A)^3 by ring,u]
    linear_combination H^2*h
  rw [r,pow_succ A 3,l]
  ring

theorem Chart.inverse {n x z : ℤ} (h : Chart n x z) :
    ∃ p q : ℤ, IsCoprime p q ∧ (left4 p q x z)^4+n*(h6 p q)^2*right4 p q x z=0 := by
  obtain ⟨p,q,a,d,nq,g,hn,hx,hz⟩ := h.coordinates
  have hl : (q:ℚ)^2 * (left4 p q x z:ℚ) = -a*(h6 p q:ℚ) := by
    unfold left4 h6
    push_cast
    linear_combination ((2*p^3-q^3)/3)*hx - ((4*p^3+q^3)/3)*hz
  have hr : (q:ℚ)^2 * (right4 p q x z:ℚ) = -a*(h6 p q:ℚ)*(1-d) := by
    unfold right4 h6
    push_cast
    linear_combination ((8*p^3-q^3)/3)*hx - (4*(p^3+q^3)/3)*hz
  refine ⟨p,q,g,?_⟩
  have k : (n:ℚ)*(1-d)*q^6=a^3*(h6 p q:ℚ) := by simpa [h6] using hn
  exact_mod_cast eliminate (by exact_mod_cast nq) k hl hr

#print axioms Chart.inverse

end ThreeCubesResearch.BinaryContact
