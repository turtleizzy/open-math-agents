import Dec30IXSpanDual

/-! Divisibility of the two-cut resultant after an anisotropic change of frame. -/
namespace ThreeCubesResearch.IX.Span

/-- Substitution X ↦ t X and Y ↦ l X + r Y. -/
def Q.shift (a : Q) (t l r : ℤ) : Q :=
  ⟨t^2*a.x + t*l*a.y + l^2*a.z, r*(t*a.y + 2*l*a.z), r^2*a.z⟩

theorem shift_eval (a : Q) (t l r x y : ℤ) :
    (a.shift t l r).val x y = a.val (t*x) (l*x+r*y) := by
  simp only [Q.val,Q.shift]
  ring

/-- In the formula for the transformed residual, the coefficient of Y²
picks up two full powers of the denominator content. -/
theorem residual_last {a : Q} {t l r : ℤ} (hr : r ≠ 0)
    (h : IsCoprime t l ∨ IsCoprime t r)
    (f : t^2*r ∣ (a.shift t l r).x) (g : t^2*r ∣ (a.shift t l r).y)
    (i : t^2*r ∣ (a.shift t l r).z) : t^2 ∣ a.z := by
  simp only [Q.shift] at f g i
  rcases h with h|h
  · have f' := dvd_trans (dvd_mul_right (t^2) r) f
    rw [mul_comm (t^2) r] at g
    have g' := (mul_dvd_mul_iff_left hr).mp g
    have k : t^2 ∣ l^2*a.z := by
      rw [show l^2*a.z =
        t^2*a.x + l*(t*a.y + 2*l*a.z) - (t^2*a.x + t*l*a.y + l^2*a.z) by ring]
      exact dvd_sub (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right g' _)) f'
    exact h.pow.dvd_of_dvd_mul_left k
  · have k := dvd_trans (dvd_mul_right (t^2) r) i
    exact h.pow.dvd_of_dvd_mul_left k

theorem last_transfer {a b : Q} {t l r c : ℤ}
    (ht : t ≠ 0) (hr : r ≠ 0)
    (eq : a.shift t l r = Q.scale (t^2*r) b) (h : a.z = t^2*c) : b.z = r*c := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht) hr)
  have he := congrArg Q.z eq
  simp only [Q.scale,Q.shift,h] at he
  rw [← he]
  ring

theorem order {u v : Q} {t l r z : ℤ}
    (hu : t^2*z ∣ u.z) (hv : r*z ∣ v.z) :
    (t*r)^2*z ∣ res22 (u.shift t l r) v := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  let x := t*u.x+l*u.y+l^2*t*z*a
  let y := u.y+2*l*t*z*a
  have e : u.shift t l r = ⟨t*x,t*r*y,t^2*r^2*z*a⟩ := by
    simp only [Q.shift,ha,Q.mk.injEq,x,y]
    constructor
    · ring
    constructor <;> ring
  refine ⟨z*(x*b-t*r*a*v.x)^2 - (x*v.y-r*y*v.x)*(y*b-t*a*v.y),?_⟩
  rw [e]
  simp only [res22,hb]
  ring

theorem combine {P R w q n : ℤ} (h : IsCoprime R P)
    (hp : P ∣ n) (hr : R ∣ w*q*n) : R*P ∣ w*q*n :=
  h.mul_dvd hr (dvd_mul_of_dvd_right hp _)

#print axioms shift_eval
#print axioms residual_last
#print axioms last_transfer
#print axioms order
#print axioms combine

end ThreeCubesResearch.IX.Span
