import Dec30QCCoxTurn

/-! The remaining two arms at the Eisenstein plane. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

def leftArm (n a : ℤ) (A : Vec ℤ) (B : Vec Eis) : Vec Eis :=
  delta (adj (n:Eis) (turn A)) (sc (star W*a) (turn (R n B)))

def rightArm (n : ℤ) (q : Eis) (D : Vec ℤ) (E : Vec Eis) : Vec Eis :=
  delta (sc (star q) (adj (n:Eis) E)) (sc W (mul (n:Eis) (liftE D) (conj E)))

variable {n x y z : ℤ} {p q : Eis} {A D : Vec ℤ} {B E : Vec Eis}

theorem arm_turn (h : Lift n p A B (beta y z) x) :
    mul (n:Eis) (turn A) (leftArm n p.norm A B)=
      sc ((p.norm:Eis)^2) (plane (star W*x+y+z)) := by
  have hN : N n A=p.norm^2*(y+z) := h.balance
  rw [leftArm,mul_delta,mul_adj',sc_mul,←turn_mul,h.row,turn_sc,norm_turn,hN]
  apply Vec.ext <;> simp only [turn,sc,thetaSub,plane,delta,scalar,
    Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_zero]
  · ring
  · linear_combination -(p.norm:Eis)^2*Wnorm
  · ring

theorem mixed_mul (n : ℤ) (D : Vec ℤ) (E : Vec Eis) :
    mul (n:Eis) E (mul (n:Eis) (liftE D) (conj E))=liftE (mul n D (R n E)) := by
  rw [swap,lift_mul,R_cast]

theorem arm_right (g : Lift n q D E (beta x z) y) :
    mul (n:Eis) E (rightArm n q D E)=sc (W*q*star q) (plane (star W*x+y+z)) := by
  rw [rightArm,mul_delta,sc_mul,mul_adj',sc_mul,mixed_mul,g.row,lift_sc,g.col,
    beta_scaled,NormGrid.norm_eis]
  apply Vec.ext <;> simp only [liftE,sc,thetaSub,plane,delta,scalar,
    Int.cast_neg,Int.cast_one,Int.cast_zero] <;> ring

theorem eis_fill (hn : ¬∃ i : ℤ, i^3=n) (h : Lift n p A B (beta y z) x)
    (g : Lift n q D E (beta x z) y) (ed : beta x z ∣ ev (y:Eis) E) :
    ∃ H, mul (n:Eis) E H=sc (W*q) (leftArm n p.norm A B) ∧
      sc (star q) (mul (n:Eis) (turn A) H)=sc ((p.norm:Eis)^2) (rightArm n q D E) := by
  have he : x^3+y^3+z^3=n := by
    have e : y^3+z^3+x^3=n := h.sound
    linear_combination e
  have e : (star W*x)^3+(y:Eis)^3+(z:Eis)^3=n := by
    rw [mul_pow,Z3,one_mul,←Int.cast_pow,←Int.cast_pow,←Int.cast_pow,
      ←Int.cast_add,←Int.cast_add,he]
  obtain ⟨h₀,hβ⟩ := away hn he
  obtain ⟨_,hγ⟩ := away (x:=y) (y:=x) (z:=z) hn (by rw [add_comm (y^3),he])
  rw [beta_scaled] at hγ ed
  refine fill e (by rw [←Int.cast_add]; exact_mod_cast h₀)
    (right_ne_zero_of_mul hγ) (pow_ne_zero _ (by exact_mod_cast
      (EisensteinResidual.norm_pos h.nonzero).ne')) (mul_ne_zero Wne g.nonzero)
    ?_ ?_ ?_ ((dvd_mul_left _ _).trans ed) (arm_turn h) (arm_right g)
  · have hN : N n A=p.norm^2*(y+z) := h.balance
    rw [norm_turn,hN,Int.cast_mul,Int.cast_pow,Int.cast_add]
  · rw [g.col,beta_scaled]
    ring
  · rw [ev_turn,←Int.cast_add]
    exact map_dvd (Int.castRingHom Eis) (eval_real h hβ)

#print axioms arm_turn
#print axioms arm_right
#print axioms eis_fill

end Cox

end ThreeCubesResearch.QC
