import Dec29FXGridHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
There is no rational parameter giving integral output on the same curve
after descent to level 135. We use s=4t=a/b in lowest terms.
-/

namespace ThreeCubesResearch.FX.Grid.Hit

def Q (a b : ℤ) := 3*a^4+33*a^3*b+75*a^2*b^2+134*a*b^3+72*b^4

def P (a b : ℤ) :=
  -9*a^6-36*a^5*b-99*a^4*b^2-84*a^3*b^3+3*a^2*b^4+246*a*b^5+32*b^6

theorem rescale (t : ℤ) : Q (4*t) 1=8*D t ∧ P (4*t) 1=8*X t := by
  unfold Q P D X
  constructor <;> ring

theorem denom {a b x : ℤ} (hab : IsCoprime a b) (hb : 0<b)
    (he : P a b=x*b^2*Q a b) : b=1 := by
  have hp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd : b ∣ 9*a^6 := by
    refine ⟨-36*a^5-99*a^4*b-84*a^3*b^2+3*a^2*b^3+246*a*b^4+32*b^5-x*b*Q a b,?_⟩
    unfold P at he
    linear_combination -he
  have ht : ¬(3:ℤ) ∣ b := by
    rintro ⟨c,rfl⟩
    have ha : (3:ℤ) ∣ a^6 := by
      refine ⟨-4*a^5*c-33*a^4*c^2-84*a^3*c^3+9*a^2*c^4+2214*a*c^5+864*c^6-
              x*c^2*(a^4+33*a^3*c+225*a^2*c^2+1206*a*c^3+1944*c^4),?_⟩
      apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
      unfold P Q at he
      linear_combination -he
    exact hp.not_isUnit (hab.isUnit_of_dvd' (hp.dvd_of_dvd_pow ha) (dvd_mul_right 3 c))
  have h₁ : b ∣ (3:ℤ)^2 := hab.symm.pow_right.dvd_of_dvd_mul_right hd
  have hu : IsUnit b := (hp.coprime_iff_not_dvd.mpr ht).symm.pow_right.isUnit_of_dvd h₁
  rw [Int.isUnit_iff] at hu
  omega

theorem no_divisor {a x : ℤ} (hx : P a 1=x*Q a 1) (hd : Q a 1 ∣ 360) : False := by
  have hq : Q a 1 ≤ 360 := Int.le_of_dvd (by decide) hd
  have hlo : -8 ≤ a := by
    by_contra! h
    let s := -9-a
    have hs : 0≤s := by unfold s; omega
    have he : Q a 1=3*s^4+75*s^3+642*s^2+1945*s+567 := by unfold Q s; ring
    rw [he] at hq
    have : 0≤3*s^4+75*s^3+642*s^2+1945*s := by positivity
    omega
  have hhi : a ≤ 1 := by
    by_contra! h
    let s := a-2
    have hs : 0≤s := by unfold s; omega
    have he : Q a 1=3*s^4+57*s^3+345*s^2+926*s+952 := by unfold Q s; ring
    rw [he] at hq
    have : 0≤3*s^4+57*s^3+345*s^2+926*s := by positivity
    omega
  have hp : Q a 1 ∣ P a 1 := ⟨x,by rw [hx,mul_comm]⟩
  have hf : ¬(Q a 1 ∣ 360 ∧ Q a 1 ∣ P a 1) := by
    interval_cases a <;> decide
  exact hf ⟨hd,hp⟩

theorem no_descent {a b x z : ℤ} (hab : IsCoprime a b) (hb : 0<b)
    (hx : P a b=x*b^2*Q a b) (hz : -360*b^4=(x+z)*Q a b) : False := by
  have h := denom hab hb hx
  subst b
  apply no_divisor (x:=x) (a:=a) (by simpa using hx)
  refine ⟨-(x+z),?_⟩
  linear_combination -hz

theorem independent : (-6:ℤ)^3+2^3+7^3=135 := by decide

#print axioms rescale
#print axioms denom
#print axioms no_divisor
#print axioms no_descent
#print axioms independent

end ThreeCubesResearch.FX.Grid.Hit
