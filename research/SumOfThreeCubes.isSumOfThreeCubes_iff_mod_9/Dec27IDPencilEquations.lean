import Dec27IDPencilDescent

/-! The two equations from the residue calculation imply an integral divisibility. -/
namespace ThreeCubesResearch.ID.Pencil

def P (a v : ℤ) := 3*a^4-3*a^2*v^2+2*v^4

structure Equations (r d : ℚ) (b k e : ℤ) : Prop where
  root : Quartic d r=0
  sign : e^2=1
  one : d*b+(r+d/3)*k = -(e:ℚ)-d/3
  two : d*(5/3-d^2/27)*b+(r^3+2*d/3)*k= -2*e/3-d/2

variable {r d : ℚ} {b k e a v : ℤ}

theorem clearRoot (h : Quartic d r=0) (ha : (a:ℚ)=r*v) :
    (P a v:ℚ)= -d*a^3*v := by
  unfold Quartic at h
  unfold P
  push_cast
  rw [ha]
  linear_combination (v:ℚ)^4*h

theorem equationsDvd (h : Equations r d b k e) (ha : (a:ℚ)=r*v) :
    P a v ∣ 72*a^9*v^5 := by
  have hp := clearRoot h.root ha
  have h₁ : 3*a^4*k+3*e*a^3*v=P a v*(3*b+k+1) := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [hp,ha]
    linear_combination 3*r^3*(v:ℚ)^4*h.one
  have h₂ : 54*a^12*k+36*e*a^9*v^3=P a v*((90*b+36*k+27)*a^6*v^2-2*(P a v)^2*b) := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [hp,ha]
    linear_combination 54*r^9*(v:ℚ)^12*h.two
  let R := (90*b+36*k+27)*a^6*v^2-2*(P a v)^2*b-18*a^8*(3*b+k+1)
  have H : 18*e*a^9*v*(2*v^2-3*a^2)=P a v*R := by
    unfold R
    linear_combination h₂-18*a^8*h₁
  refine ⟨54*a^9*v+e*(3*a^2-v^2)*R,?_⟩
  have he : e^2=1 := h.sign
  unfold P at H ⊢
  linear_combination e*(3*a^2-v^2)*H-18*a^9*v*(3*a^2-v^2)*(2*v^2-3*a^2)*he

#print axioms equationsDvd
end ThreeCubesResearch.ID.Pencil
