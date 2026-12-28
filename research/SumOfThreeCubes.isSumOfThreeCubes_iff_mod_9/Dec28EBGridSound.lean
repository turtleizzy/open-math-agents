import Dec28EBGrid

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {n m x y z : R} {A : Vec R} {B : Vec (E R)}

def Q (x y : R) := x^2-x*y+y^2

theorem Lift.invariant (h : Lift n m A B x y z) :
    m^3*(x^3+y^3+z^3-n)=0 := by
  have j := congrArg (N n) h.row
  rw [norm_mul,norm_sc,norm_theta,h.balance,norm_factor,h.col,norm_eq] at j
  dsimp only at j
  linear_combination j

theorem Lift.sound [IsDomain R] (h : Lift n m A B x y z) (u : m≠0) :
    x^3+y^3+z^3=n :=
  sub_eq_zero.mp ((mul_eq_zero.mp h.invariant).resolve_left (pow_ne_zero 3 u))

theorem divide_row {P : Vec R} (h : N n P=Q x y) (j : IsUnit (Q x y))
    (e : x^3+y^3+z^3=n) :
    ∃ U : Vec R, mul n U P=thetaSub z ∧ N n U=x+y := by
  obtain ⟨a,ha⟩ := j
  let U := sc (↑a⁻¹:R) (mul n (thetaSub z) (adj n P))
  have row : mul n U P=thetaSub z := by
    unfold U
    rw [mul_sc,adj_cancel,h,←ha]
    apply Vec.ext <;> simp [sc,←mul_assoc]
  refine ⟨U,row,?_⟩
  have g := congrArg (N n) row
  rw [norm_mul,norm_theta,h] at g
  apply IsUnit.mul_left_cancel (show IsUnit (Q x y) from ⟨a,ha⟩)
  unfold Q at *
  linear_combination g-e

theorem norm_lifts (e : x^3+y^3+z^3=n) (h : N (put n) B=⟨x,y⟩) (j : IsUnit (Q x y)) :
    Full n 1 := by
  have g : N n (factor n B)=Q x y := by rw [norm_factor,h,norm_eq];rfl
  obtain ⟨U,row,w⟩ := divide_row g j e
  refine ⟨U,B,x,y,z,⟨?_,?_,?_⟩,e⟩
  · rw [row]
    apply Vec.ext <;> simp [sc]
  · simpa using h
  simpa using w

#print axioms Lift.sound
#print axioms norm_lifts

end ThreeCubesResearch.FixedGrid
