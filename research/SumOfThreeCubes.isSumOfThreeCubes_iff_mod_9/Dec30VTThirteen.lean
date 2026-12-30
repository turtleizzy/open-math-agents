import Dec30VTSeven

/-! Two degree-six factors of Y₁₃/Y, each between cubes by a denominator-nine bound. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁
set_option maxHeartbeats 2100000

namespace Thirteen

variable {d b q x Y Z W M : ℤ}

def S (r : ℤ) := r^6-5*r^4+6*r^2-1
def T (r : ℤ) := r^5-4*r^3+3*r
def low (r : ℤ) := S r-T r
def high (r : ℤ) := S r+T r

theorem squeeze (l : (M-1)^3<729*x) (h : 729*x<(M+1)^3) (m : ¬3∣M) : ¬Cube x := by
  rintro ⟨a,e⟩
  have t := (show Odd 3 by decide).strictMono_pow (R:=ℤ)
  rw [e,show (729:ℤ)*a^3=(9*a)^3 by ring] at l h
  have := t.lt_iff_lt.mp l
  have := t.lt_iff_lt.mp h
  omega

theorem between (h : 4≤x) : ¬Cube (low x) ∧ ¬Cube (high x) := by
  obtain ⟨r,a⟩ := le_iff_exists_nonneg_add.mp h
  obtain ⟨v,k⟩ := a
  subst x
  constructor
  · refine squeeze (M:=9*(4+r)^2-3*(4+r)-16) ?_ ?_ (by omega)
    · rw [←sub_pos]
      convert (show 0<243*r^4+4077*r^3+22626*r^2+47934*r+32624 by positivity) using 1
      unfold low S T
      ring
    rw [←sub_pos]
    convert (show 0<243*r^4+3375*r^3+18468*r^2+48114*r+48114 by positivity) using 1
    unfold low S T
    ring
  refine squeeze (M:=9*(4+r)^2+3*(4+r)-16) ?_ ?_ (by omega)
  · rw [←sub_pos]
    convert (show 0<243*r^4+3699*r^3+18090*r^2+28962*r+5120 by positivity) using 1
    unfold high S T
    ring
  rw [←sub_pos]
  convert (show 0<243*r^4+4401*r^3+30780*r^2+97038*r+112482 by positivity) using 1
  unfold high S T
  ring

theorem prime (x : ℤ) : IsCoprime (low (2*x)) (high (2*x)) :=
  ⟨32*x^6-48*x^4+18*x^2-1,-32*x^6+32*x^5+32*x^4-32*x^3-6*x^2+6*x,
    by unfold low high S T;ring⟩

theorem odd_y (e : Pell.Solution₁ d) (n : ℕ) :
    (e^(2*n+1)).y*e.y=(e^(n+1)).y^2-(e^n).y^2 := by
  rw [show 2*n+1=n+n+1 by omega,pow_succ e (n+n),pow_add e n n,pow_succ e n]
  simp only [x_mul,y_mul]
  linear_combination -(e^n).y^2*e.prop

theorem factors (e : Pell.Solution₁ d) (x : 1<e.x) :
    (e^13).y=e.y*low (2*e.x)*high (2*e.x) := by
  have s : (e^7).y=e.y*S (2*e.x) := by
    rw [Seven.factors]
    unfold S Seven.low Seven.high
    ring
  have t : (e^6).y=e.y*T (2*e.x) := by
    rw [show 6=3+3 by decide,pow_add,y_mul,(triple_pell e).2]
    unfold T
    linear_combination e.y*(2*e.x-1)*(2*e.x+1)*(triple_pell e).1
  apply mul_right_cancel₀ (y_ne_zero_of_one_lt_x x)
  have k : (e^13).y*e.y=(e^7).y^2-(e^6).y^2 := odd_y e 6
  rw [k,s,t]
  unfold low high
  ring

theorem remainder (e : Pell.Solution₁ d) :
    d*e.y ∣ low (2*e.x)*high (2*e.x)-13 := by
  let r := 2*e.x
  let F := r^10-7*r^8+17*r^6-16*r^4+6*r^2+3
  refine ⟨4*e.y*F,?_⟩
  unfold low high S T F r
  linear_combination 4*((2*e.x)^10-7*(2*e.x)^8+17*(2*e.x)^6-16*(2*e.x)^4+
    6*(2*e.x)^2+3)*e.prop

theorem extract (p : Prime q) (c : IsCoprime Z W) (u : b*Y ∣ Z*W-q)
    (v : ¬q∣Z) (a : Cube (b^2*(Y*Z*W))) : Cube Z := by
  obtain ⟨i,j,e⟩ := p.coprime_iff_not_dvd.mpr v
  obtain ⟨m,g⟩ := u
  have r : IsCoprime Z (b*Y) := ⟨j+i*W,-i*m,by linear_combination e+i*g⟩
  have h : IsCoprime Z (b^2*Y*W) := (r.of_mul_right_left.pow_right.mul_right
    r.of_mul_right_right).mul_right c
  obtain ⟨z,hz⟩ := a
  rw [show b^2*(Y*Z*W)=Z*(b^2*Y*W) by ring] at hz
  exact (Int.eq_pow_of_mul_eq_pow_odd h (by decide) hz).1

theorem split (p : Prime q) (c : IsCoprime Z W) (u : b*Y ∣ Z*W-q)
    (a : Cube (b^2*(Y*Z*W))) : Cube Z ∨ Cube W := by
  by_cases t : q∣Z
  · have v : ¬q∣W := by
      intro i
      obtain ⟨m,n,h⟩ := c
      apply p.not_dvd_one
      rw [←h]
      exact dvd_add (dvd_mul_of_dvd_right t m) (dvd_mul_of_dvd_right i n)
    rw [mul_comm Z W] at u
    rw [show Y*Z*W=Y*W*Z by ring] at a
    exact Or.inr (extract p c.symm u v a)
  exact Or.inl (extract p c u t a)

theorem thirteenth (db : b∣d) (e : Pell.Solution₁ d) (x : 1<e.x) :
    ¬Cube (b^2*(e^13).y) := by
  intro g
  rw [factors e x] at g
  have v := between (show 4≤2*e.x by omega)
  have w := (mul_dvd_mul db (dvd_refl e.y)).trans (remainder e)
  have p : Prime (13:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact (split p (prime e.x) w g).elim v.1 v.2

#print axioms thirteenth

end Thirteen

theorem Chart.blocked_thirteen {n : ℤ} (q : Chart n) (e : q.Unit) (x : 1<e.x)
    (h : q.Ready (q.U (e^13)) (e^13).y) : ¬Cube (q.C (q.U (e^13)) (e^13).y) := by
  have db : q.b∣q.disc := ⟨q.s^2*q.b-q.l*q.a,by unfold disc;ring⟩
  exact fun c => Thirteen.thirteenth db e x (h.third.mp c).2

#print axioms Chart.blocked_thirteen

end ThreeCubesResearch.VT
