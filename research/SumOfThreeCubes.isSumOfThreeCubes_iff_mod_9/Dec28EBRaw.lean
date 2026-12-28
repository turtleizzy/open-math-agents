import Dec28EBUnit
import Mathlib.Tactic.Positivity

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}
def F (R D T : ℚ) :=
  D^3*T^3+2*D^2*R^2+21*D^2*R*T^2+45*D^2*T^4+3*D*R^2*T+
  45*D*R*T^3+135*D*T^5+9*R^2*T^2+27*R*T^4+108*T^6

def U (R D T : ℚ) := D*R+4*D*T^2+6*T^3
def V (R D T : ℚ) := -R^2-3*R*T^2+D*T^3
def W (D T : ℚ) := 9*T^2+3*D*T-D^2

theorem identity (R T : ℚ) :
    3*U R (R-1) T^2-W (R-1) T*V R (R-1) T = F R (R-1) T := by
  unfold U V W F
  ring

theorem regular (r : R≠0) (e : F R (R-1) T=0) (u : U R (R-1) T≠0) :
    R-1≠0 ∧ T≠0 := by
  have d : R-1≠0 := by
    intro h
    rw [h,sub_eq_zero.mp h] at e u
    have t : T ≠ 0 := fun hz => u (by simp [U,hz])
    have g : 1+3*T^2+12*T^4 ≠ 0 := by positivity
    apply mul_ne_zero (mul_ne_zero (by decide : (9:ℚ)≠0) (pow_ne_zero 2 t)) g
    unfold F at e
    linear_combination e
  refine ⟨d,?_⟩
  intro h
  apply mul_ne_zero (mul_ne_zero (by decide : (2:ℚ)≠0) (pow_ne_zero 2 d)) (pow_ne_zero 2 r)
  unfold F at e
  rw [h] at e
  linear_combination e

theorem cube_barrier (h : H x 0) (q : H (x^3-2) 2) : False := by
  have j : H (x+1) 1 := by
    apply H.root
    have s := (e3.high.mul h).mul (h.add e1.high)
    exact (((q.lower (by decide : (1:ℤ)≤2)).add e3.high).add s).ofEq (by ring)
  have r := (e3.high.mul h).mul j
  have f : H 3 2 := ((((j.pow 3).lower (by decide : (2:ℤ)≤3*1)).sub r).sub q).ofEq (by ring)
  have := e3.full f
  omega

theorem pole_barrier (h : H D 0) (a : E x 0)
    (q : H (D^3+15*D^2*x+15*D*x^2+4*x^3) 2) : False := by
  have j : H (D+x) 1 := by
    apply H.root
    have r := ((e12.high.mul h).mul a.high).mul (h.add a.high)
    exact (((q.lower (by decide : (1:ℤ)≤2)).sub r).sub (e3.high.mul (a.pow 3).high)).ofEq (by ring)
  have r := ((e12.high.mul h).mul a.high).mul j
  have f : H (3*x^3) 2 := ((q.sub r).sub ((j.pow 3).lower (by decide : (2:ℤ)≤3*1))).ofEq (by ring)
  have := (e3.mul (a.pow 3)).full f
  omega

#print axioms regular
#print axioms cube_barrier
#print axioms pole_barrier

end ThreeCubesResearch.QuadraticContact
