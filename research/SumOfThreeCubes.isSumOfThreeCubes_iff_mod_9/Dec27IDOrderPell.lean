import Dec27IDOrderAdj

namespace ThreeCubesResearch.ID.Order

theorem pell_parameters {R : Type*} [CommRing R] (j l b c : R) :
    norm (c+j-l^2) (j*l-b) j (-l) 1 = b^2-b*c*l+j*c^2 := by
  rw [pell]
  ring

theorem third_power {R : Type*} [CommRing R] (h l δ : R) :
    let j := δ+h*l-h^2
    let c := (l-2*h)^2-δ
    let b := h*c+δ*(l-2*h)
    let A := c+j-l^2
    let B := j*l-b
    b^2-b*c*l+j*c^2=δ^3 ∧ h^3+A*h+B=3*δ*h ∧
    norm A B j (-l) 1 = δ^3 := by
  dsimp only
  rw [pell_parameters]
  constructor
  · ring
  constructor <;> ring

theorem ratio_divisor {P Q h A B t : ℤ}
    (ha : A= -6*P*Q) (hb : B=3*P*Q*(P+Q))
    (hf : h^3+A*h+B=t) : A ∣ 2*(h^3-t) := by
  refine ⟨P+Q-2*h,?_⟩
  rw [← hf,ha,hb]
  ring

#print axioms pell_parameters
#print axioms third_power
#print axioms ratio_divisor

end ThreeCubesResearch.ID.Order
