import Mathlib

/-! Absolute height and dyadic precision for the growing digit argument. -/
namespace ThreeCubesResearch.Stride

/-- Absolute value at most two to the indicated power. -/
def Bits (n : ℕ) (x : ℤ) : Prop := |x| ≤ 2^n

/-- Divisible to the indicated dyadic precision. -/
def Deep (n : ℕ) (x : ℤ) : Prop := (2:ℤ)^n ∣ x

variable {n m k : ℕ} {x y : ℤ}

theorem Bits.mono (h : Bits n x) (l : n ≤ m) : Bits m x :=
  le_trans h (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) l)

theorem Bits.add (h : Bits n x) (g : Bits m y) : Bits (max n m+1) (x+y) := by
  unfold Bits
  rw [pow_succ,mul_two]
  exact le_trans (abs_add_le x y)
    (add_le_add (h.mono (le_max_left _ _)) (g.mono (le_max_right _ _)))

theorem Bits.neg (h : Bits n x) : Bits n (-x) := by simpa [Bits] using h

theorem Bits.sub (h : Bits n x) (g : Bits m y) : Bits (max n m+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Bits.mul (h : Bits n x) (g : Bits m y) : Bits (n+m) (x*y) := by
  unfold Bits
  rw [abs_mul,pow_add]
  exact mul_le_mul h g (abs_nonneg _) (by positivity)

theorem Bits.pow (h : Bits n x) (r : ℕ) : Bits (n*r) (x^r) := by
  unfold Bits
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem Bits.dvd (h : Bits n x) (nx : x≠0) (d : y ∣ x) : Bits n y :=
  le_trans (Int.le_of_dvd (abs_pos.mpr nx) ((abs_dvd ..).mpr ((dvd_abs ..).mpr d))) h

theorem Bits.zero (s : Bits n x) (d : Deep m x) (l : n < m) : x=0 := by
  by_contra h
  have e : |(2:ℤ)^m| ≤ (2:ℤ)^n := s.dvd h d
  rw [abs_of_pos (by positivity)] at e
  exact (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) l).not_ge e

theorem Deep.down (h : Deep m x) (l : n ≤ m) : Deep n x :=
  (pow_dvd_pow _ l).trans h

theorem Deep.mul_left (d : Deep n y) (x : ℤ) : Deep n (x*y) := dvd_mul_of_dvd_right d _
theorem Deep.mul_right (d : Deep n x) (y : ℤ) : Deep n (x*y) := dvd_mul_of_dvd_left d _
theorem Deep.add (d : Deep n x) (e : Deep n y) : Deep n (x+y) := dvd_add d e
theorem Deep.sub (d : Deep n x) (e : Deep n y) : Deep n (x-y) := dvd_sub d e

theorem power_cancel {p : ℕ} (hp : Nat.Prime p) (d : (p:ℤ)^m ∣ x*y) (s : Bits n x)
    (nx : x≠0) (l : n+k ≤ m) : (p:ℤ)^k ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hy : y=0
  · simp [hy]
  have vx : padicValInt p x ≤ n := by
    by_contra! h
    have e : (p:ℤ)^padicValInt p x ∣ x := padicValInt_dvd _
    have v : |(p:ℤ)^padicValInt p x| ≤ 2^n := s.dvd nx e
    rw [abs_of_nonneg (by positivity)] at v
    have ge : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
    exact (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) h).not_ge
      ((pow_le_pow_left₀ (by decide : (0:ℤ)≤2) ge _).trans v)
  rw [padicValInt_dvd_iff,padicValInt.mul nx hy] at d
  rw [padicValInt_dvd_iff]
  have g := mul_ne_zero nx hy
  omega

theorem Deep.cancel (d : Deep m (x*y)) (s : Bits n x) (nx : x≠0)
    (l : n+k ≤ m) : Deep k y := by
  have h := power_cancel Nat.prime_two (by simpa [Deep] using d) s nx l
  simpa [Deep] using h

#print axioms Bits.zero
#print axioms Deep.cancel

end ThreeCubesResearch.Stride
