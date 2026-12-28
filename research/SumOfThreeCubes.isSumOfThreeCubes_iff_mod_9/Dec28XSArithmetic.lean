import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-!
Elementary denominator bounds for a short integral direction or its normal.
-/
namespace ThreeCubesResearch.XS

/-- A coordinate step of length at most two in each component has
cube sum of absolute value at most 24. -/
theorem cube_bound {a b c : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) :
    |a^3+b^3+c^3| ≤ 24 := by
  have one (r : ℤ) (hr : |r| ≤ 2) : |r^3| ≤ 8 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 3
  have u := abs_add_le (a^3+b^3) (c^3)
  have v := abs_add_le (a^3) (b^3)
  linarith [one a ha, one b hb, one c hc]

theorem cross_bound {a b c d : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hc : |c| ≤ 2) (hd : |d| ≤ 2) : |a*b-c*d| ≤ 8 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h := mul_le_mul ha hb (abs_nonneg b) (show (0:ℤ) ≤ 2 by decide)
  have k := mul_le_mul hc hd (abs_nonneg d) (show (0:ℤ) ≤ 2 by decide)
  linarith

/-- Cancel a power of the numerator against a power of its coprime denominator. -/
theorem den_cancel (t : ℚ) {a : ℤ} (j k : ℕ)
    (h : (t.den:ℤ)^j ∣ a*t.num^k) : (t.den:ℤ)^j ∣ a := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at h ⊢
  rw [Int.natAbs_mul, Int.natAbs_pow] at h
  exact ((t.reduced.symm.pow_left j).pow_right k).dvd_of_dvd_mul_right h

theorem num_cancel (t : ℚ) {a : ℤ} (j k : ℕ)
    (h : t.num^j ∣ a*(t.den:ℤ)^k) : t.num^j ∣ a := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow] at h ⊢
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  exact ((t.reduced.pow_left j).pow_right k).dvd_of_dvd_mul_right h

theorem ratio (x y : ℚ) {a b : ℤ} (hx : x ≠ 0) (ha : a ≠ 0)
    (hle : |a| ≤ |b|) (hb : |b| ≤ 8)
    (eq : (a:ℚ)*y^2=(b:ℚ)*x^2) : ∃ r : ℤ, |r| ≤ 2 ∧ y=r*x := by
  let t := y/x
  have ht : y = t*x := (div_mul_cancel₀ y hx).symm
  have e : (a:ℚ)*t^2=b := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hx)
    rw [← eq, ht]
    ring
  have f : a*t.num^2=b*(t.den:ℤ)^2 := by
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [← Rat.mul_den_eq_num t, mul_pow, ← mul_assoc, e]
  have hnum : t.num^2 ∣ b := num_cancel t 2 2 (by rw [← f]; exact dvd_mul_left _ _)
  have bpos : 0 < |b| := (abs_pos.mpr ha).trans_le hle
  have hle' := Int.le_of_dvd bpos ((dvd_abs ..).mpr hnum)
  have hn : |t.num| ≤ 2 := by
    by_contra h
    have ht3 : 3 ≤ |t.num| := by omega
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ)≤3) ht3 2
    rw [sq_abs] at hh
    linarith
  have dpos : 0 < (t.den:ℤ) := by exact_mod_cast t.den_pos
  have hd : (t.den:ℤ) ≤ |t.num| := by
    have hh := congrArg abs f
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos dpos] at hh
    apply le_of_sq_le_sq _ (abs_nonneg _)
    apply le_of_mul_le_mul_left _ bpos
    rw [← hh]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hd1 : t.den = 1 := by
    by_contra h
    have h₁ : t.den = 2 := by omega
    have h₂ : t.num.natAbs = 2 := by
      have h' : (t.num.natAbs:ℤ) = |t.num| := Int.natCast_natAbs _
      omega
    have := t.reduced
    rw [h₁,h₂] at this
    exact (by decide : ¬ Nat.Coprime 2 2) this
  refine ⟨t.num,hn,?_⟩
  have em := Rat.mul_den_eq_num t
  rw [hd1, Nat.cast_one, mul_one] at em
  rw [← em, ← ht]

/-- A rational cube with a coefficient of absolute value at most 24
has denominator at most two. -/
theorem twice_integral (t : ℚ) {f n : ℤ} (hf : f ≠ 0) (hb : |f| ≤ 24)
    (he : (f:ℚ)*t^3=n) : ∃ m : ℤ, 2*t=m := by
  have eq : f*t.num^3=n*(t.den:ℤ)^3 := by
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [← Rat.mul_den_eq_num t, mul_pow, ← mul_assoc, he]
  have hd : (t.den:ℤ)^3 ∣ f := den_cancel t 3 3 (by rw [eq]; exact dvd_mul_left _ _)
  have bound := Int.le_of_dvd (abs_pos.mpr hf) ((dvd_abs ..).mpr hd)
  have h : t.den=1 ∨ t.den=2 := by
    by_contra! h
    have hh : (3:ℤ) ≤ t.den := by have := t.den_pos; omega
    have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) hh 3
    linarith
  have em := Rat.mul_den_eq_num t
  rcases h with h|h
  · rw [h,Nat.cast_one,mul_one] at em
    exact ⟨2*t.num, by push_cast; linear_combination 2*em⟩
  · exact ⟨t.num, by rw [h] at em; push_cast at em; linarith⟩

/-- The denominator of a multiple root enters the leading coefficient twice. -/
theorem double_den (t : ℚ) (a b c d : ℤ)
    (eq : (a:ℚ)*t^3+3*b*t^2+3*c*t+d=0)
    (der : (a:ℚ)*t^2+2*b*t+c=0) : (t.den:ℤ)^2 ∣ a := by
  have h : (b:ℚ)*t^2+2*c*t+d=0 := by linear_combination eq - t*der
  have e₁ : b*t.num^2+2*c*t.num*t.den+d*(t.den:ℤ)^2=0 := by
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [← Rat.mul_den_eq_num t]
    linear_combination (t.den:ℚ)^2*h
  have e₂ : a*t.num^2+2*b*t.num*t.den+c*(t.den:ℤ)^2=0 := by
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [← Rat.mul_den_eq_num t]
    linear_combination (t.den:ℚ)^2*der
  have db : (t.den:ℤ)^1 ∣ b := den_cancel t 1 2
    ⟨-2*c*t.num-d*t.den, by linear_combination e₁⟩
  obtain ⟨k,hk⟩ := db
  exact den_cancel t 2 2 ⟨-2*k*t.num-c,
    by linear_combination e₂ - 2*t.num*(t.den:ℤ)*hk⟩

/-- A repeated root of a cubic over a field of characteristic zero
is rational when the coefficients are integers. -/
theorem rational_root {K : Type*} [Field K] [CharZero K]
    (t : K) (a b c d : ℤ) (ha : a ≠ 0)
    (eq : (a:K)*t^3+3*b*t^2+3*c*t+d=0)
    (der : (a:K)*t^2+2*b*t+c=0) : ∃ r : ℚ, (r:K)=t := by
  have h : (b:K)*t^2+2*c*t+d=0 := by linear_combination eq - t*der
  by_cases e : (a:K)*c-b^2=0
  · have hz : ((a:K)*t+b)^2=0 := by linear_combination (a:K)*der - e
    have ha' : (a:K) ≠ 0 := by exact_mod_cast ha
    have hz' : (a:K)*t+b=0 := sq_eq_zero_iff.mp hz
    refine ⟨-(b:ℚ)/a,?_⟩
    push_cast
    rw [div_eq_iff ha']
    linear_combination -hz'
  · have hne : (2:K)*((a:K)*c-b^2) ≠ 0 := mul_ne_zero (by norm_num) e
    refine ⟨((b:ℚ)*c-a*d)/(2*(a*c-b^2)),?_⟩
    push_cast
    rw [div_eq_iff hne]
    linear_combination (b:K)*der - (a:K)*h

def Represented (n : ℤ) : Prop := ∃ a b c : ℤ, a^3+b^3+c^3=n

def DInt (x : ℚ_[2]) : Prop := ∃ y : ℤ_[2], (y:ℚ_[2])=x
def ZInt (x : ℚ_[2]) : Prop := ∃ a : ℤ, (a:ℚ_[2])=x
def RatValue (x : ℚ_[2]) : Prop := ∃ t : ℚ, (t:ℚ_[2])=x

theorem recover_integer {x : ℚ_[2]} (hx : DInt x) (k : ℕ)
    (h : ZInt (2^k*x)) : ZInt x := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨m,hm⟩ := h
  have eq : (m:ℤ_[2]) = 2^k*y := by
    apply PadicInt.ext
    exact_mod_cast hm
  have d : (2:ℤ)^k ∣ m := by
    have h' := (PadicInt.pow_p_dvd_int_iff (p:=2) k m)
    norm_num at h'
    exact h'.mp ⟨y,eq⟩
  obtain ⟨u,hu⟩ := d
  refine ⟨u,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (2:ℚ_[2])≠0))
  rw [← hm, hu]
  push_cast
  rfl

theorem recover_cube {x : ℚ_[2]} (hx : DInt x) (r : RatValue x)
    {f n : ℤ} (hf : f ≠ 0) (hb : |f| ≤ 24)
    (eq : (f:ℚ_[2])*x^3=n) : ZInt x := by
  obtain ⟨q,rfl⟩ := r
  have he : (f:ℚ)*q^3=n := by
    apply Rat.cast_injective (α:=ℚ_[2])
    push_cast
    exact eq
  obtain ⟨m,hm⟩ := twice_integral q hf hb he
  refine recover_integer hx 1 ⟨m,?_⟩
  rw [pow_one]
  exact_mod_cast hm.symm

theorem recover_all {x y z : ℚ_[2]} {n : ℤ}
    (hx : ZInt x) (hy : ZInt y) (hz : ZInt z)
    (eq : x^3+y^3+z^3=n) : Represented n := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  exact ⟨a,b,c,by exact_mod_cast eq⟩

#print axioms recover_integer
#print axioms recover_cube
#print axioms ratio
#print axioms twice_integral
#print axioms double_den
#print axioms rational_root
end ThreeCubesResearch.XS
