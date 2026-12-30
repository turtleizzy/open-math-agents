import Dec30VTStrong

/-! Every seventh power is obstructed, for any b dividing the Pell discriminant. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁

set_option maxHeartbeats 2000000

namespace Seven

variable {d b x Y Z W : ℤ}

def low (x : ℤ) := x^3-x^2-2*x+1
def high (x : ℤ) := x^3+x^2-2*x-1

theorem between (h : 4≤x) : ¬Cube (low x) ∧ ¬Cube (high x) := by
  have m := (show Odd 3 by decide).strictMono_pow (R:=ℤ)
  constructor
  · rintro ⟨a,e⟩
    unfold low at e
    have u : (x-1)^3<a^3 := by nlinarith [sq_nonneg (x-2)]
    have v : a^3<x^3 := by nlinarith [sq_nonneg x]
    have := m.lt_iff_lt.mp u
    have := m.lt_iff_lt.mp v
    omega
  rintro ⟨a,e⟩
  unfold high at e
  have u : x^3<a^3 := by nlinarith [sq_nonneg (x-2)]
  have v : a^3<(x+1)^3 := by nlinarith [sq_nonneg x]
  have := m.lt_iff_lt.mp u
  have := m.lt_iff_lt.mp v
  omega

theorem prime (x : ℤ) : IsCoprime (low (2*x)) (high (2*x)) :=
  ⟨4*x^3-3*x,-4*x^3+4*x^2+x-1,by unfold low high;ring⟩

theorem factors (e : Pell.Solution₁ d) :
    (e^7).y=e.y*low (2*e.x)*high (2*e.x) := by
  have t : d*e.y^2=e.x^2-1 := by linear_combination -e.prop
  calc
    _ = e.y*(7*e.x^6 + 35*e.x^4*(d*e.y^2) +
        21*e.x^2*(d*e.y^2)^2 + (d*e.y^2)^3) := by
      simp only [pow_succ,pow_zero,x_mul,y_mul,x_one,y_one]
      ring
    _ = _ := by rw [t];unfold low high;ring

theorem remainder (e : Pell.Solution₁ d) :
    d*e.y ∣ low (2*e.x)*high (2*e.x)-7 := by
  refine ⟨4*e.y*((2*e.x)^4-(2*e.x)^2+2),?_⟩
  unfold low high
  linear_combination 4*((2*e.x)^4-(2*e.x)^2+2)*e.prop

theorem extract (c : IsCoprime Z W) (u : b*Y ∣ Z*W-7)
    (v : ¬7∣Z) (a : Cube (b^2*(Y*Z*W))) : Cube Z := by
  have p : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨i,j,e⟩ := p.coprime_iff_not_dvd.mpr v
  obtain ⟨m,g⟩ := u
  have r : IsCoprime Z (b*Y) := ⟨j+i*W,-i*m,by linear_combination e+i*g⟩
  have h : IsCoprime Z (b^2*Y*W) := (r.of_mul_right_left.pow_right.mul_right
    r.of_mul_right_right).mul_right c
  obtain ⟨z,hz⟩ := a
  rw [show b^2*(Y*Z*W)=Z*(b^2*Y*W) by ring] at hz
  exact (Int.eq_pow_of_mul_eq_pow_odd h (by decide) hz).1

theorem seventh (db : b∣d) (e : Pell.Solution₁ d) (x : 1<e.x) :
    ¬Cube (b^2*(e^7).y) := by
  intro g
  rw [factors] at g
  have v := between (show 4≤2*e.x by omega)
  have r := prime e.x
  have w := (mul_dvd_mul db (dvd_refl e.y)).trans (remainder e)
  by_cases t : 7∣low (2*e.x)
  · have u : ¬7∣high (2*e.x) := by
      intro i
      obtain ⟨a,b,h⟩ := r
      have l : (7:ℤ)∣1 := h ▸ dvd_add (dvd_mul_of_dvd_right t a) (dvd_mul_of_dvd_right i b)
      omega
    rw [mul_comm (low (2*e.x))] at w
    rw [show e.y*low (2*e.x)*high (2*e.x)=e.y*high (2*e.x)*low (2*e.x) by ring] at g
    exact v.2 (extract r.symm w u g)
  exact v.1 (extract r w t g)

#print axioms seventh

end Seven

theorem Chart.blocked_seven {n : ℤ} (q : Chart n) (e : q.Unit) (x : 1<e.x)
    (h : q.Ready (q.U (e^7)) (e^7).y) : ¬Cube (q.C (q.U (e^7)) (e^7).y) := by
  have db : q.b∣q.disc := ⟨q.s^2*q.b-q.l*q.a,by unfold disc;ring⟩
  exact fun c => Seven.seventh db e x (h.third.mp c).2

#print axioms Chart.blocked_seven

end ThreeCubesResearch.VT
