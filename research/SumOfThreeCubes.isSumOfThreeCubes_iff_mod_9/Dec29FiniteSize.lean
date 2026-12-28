import Mathlib

/-! Size bounds and recovery of small integers from a single congruence. -/
namespace ThreeCubesResearch.FiniteLift

structure Small (D : ℤ) (e : ℕ) (a : ℤ) : Prop where
  ten : 10 ≤ D
  le : |a| ≤ D^e

namespace Small

variable {D a b : ℤ} {i j k : ℕ}

theorem mono (s : Small D i a) (p : i ≤ j) : Small D j a :=
  ⟨s.ten, s.le.trans (pow_le_pow_right₀ (show 1 ≤ D by have := s.ten; omega) p)⟩

theorem num (d : 10 ≤ D) (p : |a| ≤ 10) : Small D 1 a := ⟨d,by simpa using p.trans d⟩

theorem mul (s : Small D i a) (t : Small D j b) : Small D (i+j) (a*b) := by
  refine ⟨s.ten,?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul s.le t.le (abs_nonneg _) ((abs_nonneg _).trans s.le)

theorem pow (s : Small D i a) (r : ℕ) : Small D (i*r) (a^r) := by
  refine ⟨s.ten,?_⟩
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) s.le r

theorem add (s : Small D i a) (t : Small D j b) : Small D (max i j+1) (a+b) := by
  have d := s.ten
  refine ⟨d,(abs_add_le a b).trans ?_⟩
  have u := (s.mono (le_max_left i j)).le
  have v := (t.mono (le_max_right i j)).le
  rw [pow_succ]
  nlinarith only [u,v,mul_le_mul_of_nonneg_left (show 2 ≤ D by omega) ((abs_nonneg _).trans u)]

theorem neg (s : Small D i a) : Small D i (-a) := ⟨s.ten,by simpa using s.le⟩

theorem sub (s : Small D i a) (t : Small D j b) : Small D (max i j+1) (a-b) := by
  rw [sub_eq_add_neg]
  exact s.add t.neg

theorem vanish (s : Small D i a) (e : i < k) (h : D^k ∣ a) : a = 0 := by
  have d := s.ten
  by_contra ne
  have lo := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs ..).mpr h)
  exact (pow_lt_pow_right₀ (show (1:ℤ)<D by omega) e).not_ge (lo.trans s.le)

theorem lift (s : Small D i a) (e : i < k) (h : a ≡ 0 [ZMOD D^k]) : a = 0 :=
  s.vanish e (Int.modEq_zero_iff_dvd.mp h)

theorem eq (s : Small D i a) (t : Small D j b) (e : max i j + 1 < k)
    (h : a ≡ b [ZMOD D^k]) : a = b :=
  sub_eq_zero.mp ((s.sub t).vanish e h.symm.dvd)

end Small

theorem half_square {a D : ℤ} {k j : ℕ} (h : D^k ∣ a^2) (hj : j*2 ≤ k) : D^j ∣ a := by
  apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  rw [←pow_mul]
  exact (pow_dvd_pow D hj).trans h

#print axioms Small.eq
#print axioms half_square

end ThreeCubesResearch.FiniteLift
