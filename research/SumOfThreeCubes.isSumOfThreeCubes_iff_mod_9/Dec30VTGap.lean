import Dec30VTFree

/-! Two different steps of the orbit share no unbounded family of support primes. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid Pell.Solution₁

set_option maxHeartbeats 1800000

variable {n d u v x y : ℤ} {P : Test} {j : ℕ}

theorem growth (e : Pell.Solution₁ d) (h : 1<e.x) (z : 0<j) : e^j≠1 := by
  have t (g : Pell.Solution₁ d) (a : 0<g.x) (b : 0<g.y) : g^j≠1 := by
    have y := (grows g a b j).2
    intro w
    rw [w,y_one] at y
    omega
  rcases lt_or_gt_of_ne (y_ne_zero_of_one_lt_x h) with u|u
  · intro i
    exact t e⁻¹ (by rw [x_inv];omega) (by rw [y_inv];omega) (by rw [inv_pow,i,inv_one])
  exact t e (by omega) u

theorem no_return (e : Pell.Solution₁ d) (h : 0<d) (a : e.y≠0) (z : 0<j) :
    (e^j).y ≠ 0 := by
  have i : 1<(e^2).x := by
    rw [sq,x_mul]
    nlinarith [e.prop,mul_pos h (sq_pos_of_ne_zero a)]
  intro v
  apply growth (e^2) i z
  rw [←pow_mul,mul_comm,pow_mul]
  rcases eq_one_or_neg_one_iff_y_eq_zero.mpr v with m|m <;> rw [m] <;> simp

theorem incompatible (lk : ell u v≠0) (v0 : v≠0) (y0 : y≠0) (vy : v∣y)
    (h : x^2-discr u v*y^2=1) (i : v*(x-1)=ell u v*y) : False := by
  have l : x+1=v^2*y := by
    have k : x-1≠0 := by
      intro w
      rw [w,mul_zero] at i
      exact (mul_ne_zero lk y0) i.symm
    apply mul_left_cancel₀ k
    rw [show (x-1)*(v^2*y)=v*y*(v*(x-1)) by ring,i]
    unfold discr ell at *
    linear_combination h
  unfold ell at i
  have t : 2*v=4*u^3*y := by linear_combination v*l-i
  obtain ⟨b,hb⟩ := vy
  have f : 1=2*u^3*b := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) v0)
    linear_combination t+4*u^3*hb
  rw [mul_assoc] at f
  omega

variable (s : Seed n P)

def step : Pell.Solution₁ (discr s.u s.v) := Pell.Solution₁.mk s.U s.V s.norm

def delta (j : ℕ) := (s.v*((step s^j).x-1))^2-(ell s.u s.v*(step s^j).y)^2

theorem delta_ne (h : 0<j) : delta s j≠0 := by
  have v := s.pos.ne'
  have y := no_return (step s) s.signs.2.1 s.vn h
  have d : s.v∣(step s^j).y := by
    clear y h
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,y_mul]
      have i : s.v∣(step s).y :=
        (dvd_mul_of_dvd_left (dvd_mul_left s.v _) _).trans s.hV
      exact dvd_add (dvd_mul_of_dvd_right i _) (dvd_mul_of_dvd_left ih _)
  intro k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp k) with i|i
  · exact incompatible s.signs.1.ne' v y d (step s^j).prop i
  exact incompatible (x:=(step s^j).x) s.signs.1.ne' v (neg_ne_zero.mpr y) (dvd_neg.mpr d)
    (by rw [neg_sq];exact (step s^j).prop) (by rw [mul_neg];exact i)

theorem move (i j : ℕ) :
    (s.walk (i+j)).1=(step s^j).x*(s.walk i).1+
      discr s.u s.v*(step s^j).y*(s.walk i).2 ∧
    (s.walk (i+j)).2=(step s^j).y*(s.walk i).1+(step s^j).x*(s.walk i).2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←Nat.add_assoc,Seed.walk,pow_succ,x_mul,y_mul]
    dsimp only
    rw [ih.1,ih.2]
    have a : (step s).x=s.U := rfl
    have b : (step s).y=s.V := rfl
    rw [a,b]
    constructor <;>ring

#print axioms delta_ne
#print axioms move

end ThreeCubesResearch.VT.Index
