import CubicPath

/-! A common projective residue gives cubic divisibility of every raw
ordinary chord coordinate, including the denominator. -/
namespace ThreeCubesResearch.CloseChordContent
open CubicPath

def cross {R : Type*} [CommRing R] (P Q : Point R) (i : Fin 4) := Q 3*P i-P 3*Q i
def total {R : Type*} [CommRing R] (v : Point R) := v 0^3+v 1^3+v 2^3
def quad {R : Type*} [CommRing R] (P v : Point R) := P 0*v 0^2+P 1*v 1^2+P 2*v 2^2

theorem identity {R : Type*} [CommRing R] {m : R} {P Q : Point R}
    (hp : On m P) (hq : On m Q) (i : Fin 4) :
    3*(P 3)^2*(Q 3)^2*chord m P Q i =
      Q 3*total (cross P Q)*P i+(total (cross P Q)-3*Q 3*quad P (cross P Q))*cross P Q i := by
  dsimp [chord,mix,total,quad,cross,On] at *
  linear_combination (Q 3*P i-2*P 3*Q i)*(Q 3)^3*hp+
    (2*Q 3*P i-P 3*Q i)*(P 3)^3*hq

theorem cubic {m g : ℤ} {P Q : Point ℤ} (hp : On m P) (hq : On m Q)
    (cop : IsCoprime g (3*(P 3)^2*(Q 3)^2)) (close : ∀i,g∣cross P Q i) :
    ∀i,g^3∣chord m P Q i := by
  choose v hv using close
  have cubes : g^3∣total (cross P Q) := by
    refine ⟨total v,?_⟩
    dsimp [total];rw [hv 0,hv 1,hv 2];ring
  have squares : g^2∣quad P (cross P Q) := by
    refine ⟨quad P v,?_⟩
    dsimp [quad];rw [hv 0,hv 1,hv 2];ring
  intro i
  have c₃ : IsCoprime (g^3) (3*(P 3)^2*(Q 3)^2) := cop.pow_left
  apply c₃.dvd_of_dvd_mul_left
  rw [identity hp hq i]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right cubes _) _
  · rw [sub_mul]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left cubes _
    · obtain ⟨k,eq⟩ := squares
      refine ⟨3*Q 3*k*v i,?_⟩
      rw [eq,hv i];ring

#print axioms cubic
end ThreeCubesResearch.CloseChordContent
