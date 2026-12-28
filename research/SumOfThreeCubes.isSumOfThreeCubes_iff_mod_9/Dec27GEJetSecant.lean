import Dec27GEJet
import Mathlib.Tactic.Positivity

/-! The two rational parameters used in the simultaneous transfer theorem.
The local open conditions ensuring the prescribed denominator orders
are proved separately in Dec27GEJet.md. -/
namespace ThreeCubesResearch.GEJet

variable {s z x y k t a b u v n D : ℚ}

def Cut (a b k : ℚ) : ℚ :=
  (1+a^2)*k^2+(1-a^2+2*a-b^2)*k+(2-b)^2-2

theorem factor (a b k : ℚ) :
    k^3+k*(1+a*(k-1))^2+2-(2+b*(k-1))^2=(k-1)*Cut a b k := by
  unfold Cut
  ring

theorem secant (hk : k≠0) (hk' : k≠1)
    (hp : k^3+k*(1+a*(k-1))^2+2=(2+b*(k-1))^2)
    (ht : (1+a^2)*k*t=(2-b)^2-2) :
    t^3+t*(1+a*(t-1))^2+2=(2+b*(t-1))^2 := by
  have h : Cut a b k=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hk')
    rw [mul_zero,← factor,hp,sub_self]
  have g : Cut a b t=0 := by
    apply mul_left_cancel₀ hk
    unfold Cut at h ⊢
    linear_combination t*h+(t-k)*ht
  rw [← sub_eq_zero, factor, g,mul_zero]

theorem squareFiber (s z : ℚ) (hs : s ≠ 0) (hz : z ≠ 0) :
    let x := (z^2-s^6-2)/(2*s*z)
    let y := (z^2+s^6+2)/(2*z)
    (s^2)^3+s^2*x^2+2=y^2 := by
  dsimp
  field_simp
  ring

theorem pullback (hp : t^3+t*x^2+2=y^2) (hy : y≠0) :
    (2*(t^3+2)/y)^2=(t^3+2)*(4-t*(2*x/y)^2) := by
  field_simp
  linear_combination 4*(t^3+2)*hp

def slopeX (s z : ℚ) : ℚ := ((z^2-s^6-2)/(2*s*z)-1)/(s^2-1)
def slopeY (s z : ℚ) : ℚ := ((z^2+s^6+2)/(2*z)-2)/(s^2-1)
def reflected (s z : ℚ) : ℚ := ((2-slopeY s z)^2-2)/((1+slopeX s z^2)*s^2)

theorem rational_surface (hs : s ≠ 0) (hz : z ≠ 0) (hs' : s^2≠1) :
    let t := reflected s z
    let x := 1+slopeX s z*(t-1)
    let y := 2+slopeY s z*(t-1)
    t^3+t*x^2+2=y^2 := by
  dsimp only
  apply secant (pow_ne_zero 2 hs) hs'
  · unfold slopeX slopeY
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs'),div_mul_cancel₀ _ (sub_ne_zero.mpr hs'),
      add_sub_cancel,add_sub_cancel]
    exact squareFiber s z hs hz
  · unfold reflected
    exact mul_div_cancel₀ _ (by positivity)

theorem rational_transfer (hs : s ≠ 0) (hz : z ≠ 0) (hs' : s^2≠1) :
    let t := reflected s z
    let x := 1+slopeX s z*(t-1)
    let y := 2+slopeY s z*(t-1)
    let u := 2*x/y
    let v := 2*(t^3+2)/y
    let R := (t^3+1)*u^3-6*t^2*u
    let n := (t^3+2)*(R+14)/54
    let D := (R-40)/(R+14)
    y≠0 → R+14≠0 →
    Jet n 1 1 t ((2-t^2*u+v)/6) ((2-t^2*u-v)/6) ((t+u)/3) D := by
  intro t x y u v R n D hy hR
  exact elliptic (pullback (rational_surface hs hz hs') hy)
    (mul_div_cancel₀ _ (by norm_num : (54 : ℚ)≠0)) (div_mul_cancel₀ _ hR)

#print axioms secant
#print axioms rational_transfer
end ThreeCubesResearch.GEJet
