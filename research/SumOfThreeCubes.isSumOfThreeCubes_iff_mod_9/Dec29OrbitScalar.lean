import Dec29OrbitLine

/-! Scaled diagonal and level identities with integer coefficients. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
namespace Line

variable {a b c : Eis} {m L : ℤ}

theorem coord_q (iso : tr (a*b)+c.norm=0) :
    a*b=direct (step (a*b)) c.norm := by
  generalize a*b=q at iso ⊢
  unfold tr at iso
  ext <;> simp only [direct,step] <;> omega

theorem mixed_cast (q : a*b=direct m c.norm) :
    (a.norm:Eis)*mixed a b c=a^2*c*star (direct m c.norm) := by
  rw [←q,NormGrid.norm_eis,mixed,star_mul]
  ring

theorem last_eq (L : ℤ) (q : a*b=direct m c.norm) :
    a.norm*last L (a*b).re (mixed a b c) =
    (m-c.norm)*sum a c L+m*d a c := by
  have e := congrArg QuadraticAlgebra.re (mixed_cast q)
  rw [d_f] at e
  change a.norm*((a*b).re*L+(mixed a b c).re)=(m-c.norm)*(a.norm*L+f a c)+m*d a c
  simp [direct] at e
  rw [q]
  simp only [direct]
  linear_combination e

theorem level_eq (L : ℤ) (q : a*b=direct m c.norm) :
    let S := sum a c L
    a.norm^3*level L (a*b).re (mixed a b c) =
      d a c^3+S^3+3*S*(m*a.norm^2+d a c*f a c-d a c^2)-3*f a c*S^2 := by
  have e := congrArg tr (mixed_cast q)
  rw [d_f] at e
  simp [tr,direct] at e
  have s : sum a c L=a.norm*L+f a c := rfl
  dsimp only [level,tr]
  rw [q,s]
  simp only [direct]
  linear_combination a.norm^2*e + (3*a.norm*L + 2*f a c-d a c)*(d_norm a c)

#print axioms last_eq
#print axioms level_eq

end Line

end ThreeCubesResearch.FOrbit
