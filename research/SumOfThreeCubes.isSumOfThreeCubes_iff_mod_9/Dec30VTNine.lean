import Dec30VTValidity

/-! A ninth power of a nontrivial positive Pell unit cannot solve the second cube test. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁

set_option maxHeartbeats 1800000

variable {d b X Y Z W : ℤ}

theorem triple_pell (e : Pell.Solution₁ d) :
    2*(e^3).x=(2*e.x)^3-3*(2*e.x) ∧ (e^3).y=e.y*(2*e.x-1)*(2*e.x+1) := by
  rw [pow_succ,sq]
  simp only [x_mul,y_mul]
  constructor
  · linear_combination -6*e.x*e.prop
  linear_combination -e.y*e.prop

theorem extracted (db : b∣d) (p : Z*W=4*d*Y^2+3) (c : IsCoprime Z W)
    (n : ¬3∣Z) (a : Cube (b^2*(Y*Z*W))) : Cube Z := by
  obtain ⟨g,rfl⟩ := db
  obtain ⟨j,k,l⟩ := Ramified.tri n
  have z : IsCoprime Z (b*Y) :=
    ⟨k+j*W,-4*g*Y*j,by linear_combination l+j*p⟩
  have h : IsCoprime Z (b^2*Y*W) := (z.of_mul_right_left.pow_right.mul_right
    z.of_mul_right_right).mul_right c
  obtain ⟨u,v⟩ := a
  rw [show b^2*(Y*Z*W)=Z*(b^2*Y*W) by ring] at v
  exact (Int.eq_pow_of_mul_eq_pow_odd h (by decide) v).1

theorem third_factor (db : b∣d) (e : Pell.Solution₁ d)
    (a : Cube (b^2*(e^3).y)) : Cube (2*e.x+1) ∨ Cube (2*e.x-1) := by
  rw [(triple_pell e).2] at a
  have p : (2*e.x-1)*(2*e.x+1)=4*d*e.y^2+3 := by linear_combination 4*e.prop
  have c : IsCoprime (2*e.x-1) (2*e.x+1) := ⟨e.x,1-e.x,by ring⟩
  by_cases n : 3∣2*e.x-1
  · left
    rw [mul_comm] at p
    rw [show e.y*(2*e.x-1)*(2*e.x+1)=e.y*(2*e.x+1)*(2*e.x-1) by ring] at a
    exact extracted db p c.symm (by omega) a
  exact Or.inr (extracted db p c n a)

theorem gap {u x : ℤ} (y : 4≤x) (i : x^3-3*x-1 ≤ u) (j : u ≤ x^3-3*x+1) :
    ¬Cube u := by
  rintro ⟨a,rfl⟩
  have m := (show Odd 3 by decide).strictMono_pow (R:=ℤ)
  have v : (x-1)^3<a^3 := by nlinarith [sq_nonneg (x-3)]
  have w : a^3<x^3 := by omega
  have := m.lt_iff_lt.mp v
  have := m.lt_iff_lt.mp w
  omega

theorem ninth (db : b∣d) (e : Pell.Solution₁ d) (x : 1<e.x) :
    ¬Cube (b^2*(e^9).y) := by
  intro a
  rw [show 9=3*3 by decide,pow_mul] at a
  have i := (triple_pell e).1
  have v : 4≤2*e.x := by omega
  rcases third_factor db (e^3) a with h|h
  · exact gap v (by omega) (by omega) h
  exact gap v (by omega) (by omega) h

theorem Chart.blocked {n : ℤ} (q : Chart n) (e : q.Unit) (x : 1<e.x)
    (h : q.Ready (q.U (e^9)) (e^9).y) : ¬Cube (q.C (q.U (e^9)) (e^9).y) := by
  have db : q.b∣q.disc := ⟨q.s^2*q.b-q.l*q.a,by unfold disc;ring⟩
  exact fun c => ninth db e x (h.third.mp c).2

#print axioms ninth
#print axioms Chart.blocked

end ThreeCubesResearch.VT
