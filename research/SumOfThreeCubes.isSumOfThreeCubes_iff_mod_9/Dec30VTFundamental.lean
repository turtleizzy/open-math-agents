import Dec30VTBlock
import Dec30NXTorSquare

/-! The Pell discriminant is nonsquare. Usability is exactly one gcd at the fundamental unit. -/
namespace ThreeCubesResearch.VT

open Pell Pell.Solution₁ NX.Toric

set_option maxHeartbeats 1800000

variable {n A B C D : ℤ}

theorem zero_false (h : Row 0 A B C D) (d : D≠0) : False := by
  have cn : (C:ℚ)≠0 := by exact_mod_cast (h.nz d).2.2
  have p : (A:ℚ)+B+C=0 := by exact_mod_cast h.level
  have q : (A:ℚ)*B*C=(D:ℚ)^3 := by exact_mod_cast h.cube
  apply nonsquare_rat (y:=((A:ℚ)-B)/C) (t:=(D:ℚ)/C) (div_ne_zero (by exact_mod_cast d) cn)
  field_simp
  linear_combination (C:ℚ)*(A+B-C)*p-4*q

namespace Chart

variable (q : Chart n)

theorem duplicate (U V : ℤ) : q.Q U V =
    q.W U V * (q.W U V - 2*q.s*(4*q.a+q.b)*V) + q.l*q.a^2*V^2 := by
  unfold Q W
  linear_combination -q.l*q.a*V^2*q.gap-4*q.s*q.a*V^2*q.root

theorem nonsquare (a : q.a≠0) (l : q.l≠0) : ¬IsSquare q.disc := by
  rintro ⟨x,i⟩
  have b : q.b≠0 := by intro z;have := q.big;simp [z] at this
  have k : q.k≠0 := by intro z;have := q.large;simp [z] at this
  let U := q.shift x 1
  have e : q.Q U 1=0 := by rw [q.norm,i];ring
  have u : U≠0 := by
    intro z
    simp [Q,z,l,a,b] at e
  have w : q.W U 1≠0 := by
    intro z
    rw [q.duplicate,z] at e
    simp [l,a] at e
  have t : q.P U 1=n*x+q.T := by unfold U shift P T;ring
  have p : q.P U 1 ≠ 0 := by
    intro z
    apply mul_ne_zero (pow_ne_zero 3 a) b
    rw [←q.diff,i,show q.T= -(n*x) by linarith]
    ring
  have h := q.row U 1
  rw [e] at h
  simp only [zero_pow (by decide : 2≠0),mul_zero] at h
  exact zero_false h (by simp [D,k,b,p,u,w])

theorem pow_div (e : q.Unit) (j : ℕ) : e.y ∣ (e^j).y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,y_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_refl _) _) (dvd_mul_of_dvd_left ih _)

theorem usable_iff (e : q.Unit) (h : IsFundamental e) :
    q.Usable ↔ IsCoprime (3*n) e.y := by
  constructor
  · rintro ⟨u,x,y,v⟩
    obtain ⟨i,rfl⟩ := h.eq_pow_of_nonneg x y.le
    exact v.of_isCoprime_of_dvd_right (q.pow_div _ i)
  exact fun i => ⟨e,h.x_pos,h.2.1,i⟩

theorem fundamental (d : 0<q.disc) (a : q.a≠0) (l : q.l≠0) :
    ∃ e : q.Unit, IsFundamental e ∧ (q.Usable ↔ IsCoprime (3*n) e.y) := by
  obtain ⟨e,h⟩ := IsFundamental.exists_of_not_isSquare d (q.nonsquare a l)
  exact ⟨e,h,q.usable_iff _ h⟩

#print axioms fundamental

end Chart

end ThreeCubesResearch.VT
