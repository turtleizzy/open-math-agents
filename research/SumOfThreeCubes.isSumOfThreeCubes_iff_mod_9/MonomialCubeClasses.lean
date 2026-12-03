import MonomialHundredSection
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Sufficiency of the three rational cube classes and their disjointness from the hard levels. -/
namespace ThreeCubesResearch.MonomialCubeClasses

abbrev RF := RatFunc ℚ

def HasScalarMonomial (n : ℚ) : Prop :=
  ∃ (m : ℕ) (b : ℚ), 0 < m ∧ b ≠ 0 ∧ ∃ x y : RF,
    x^3 + y^3 + (algebraMap ℚ RF b * RatFunc.X^m)^3 = algebraMap ℚ RF n

theorem at_one : HasScalarMonomial 1 := by
  refine ⟨1, 1, by decide, one_ne_zero, 1, -RatFunc.X, ?_⟩
  simp
  ring

theorem at_two : HasScalarMonomial 2 := by
  refine ⟨2, -(1/6), by decide, by norm_num, 1+RatFunc.X^3/36, 1-RatFunc.X^3/36, ?_⟩
  norm_num [map_ofNat]
  ring

theorem at_hundred : HasScalarMonomial 100 := by
  obtain ⟨x, y, e⟩ := MonomialHundredSection.rational_section
  refine ⟨10, 31250000, by decide, by norm_num, x, y, ?_⟩
  simpa only [map_ofNat] using e

theorem scale {n : ℚ} (hn : HasScalarMonomial n) (c : ℚ) (hc : c ≠ 0) :
    HasScalarMonomial (n*c^3) := by
  obtain ⟨m, b, hm, hb, x, y, e⟩ := hn
  let f := algebraMap ℚ RF
  refine ⟨m, c*b, hm, mul_ne_zero hc hb, f c*x, f c*y, ?_⟩
  simp only [map_mul, map_pow]
  change (f c*x)^3+(f c*y)^3+(f c*f b*RatFunc.X^m)^3=f n*f c^3
  linear_combination (f c)^3 * e

theorem sufficient {n c a : ℚ} (hc : c=1 ∨ c=2 ∨ c=100) (ha : a≠0)
    (hn : n=c*a^3) : HasScalarMonomial n := by
  rw [hn]
  exact scale (by rcases hc with rfl|rfl|rfl; exact at_one; exact at_two; exact at_hundred) a ha

theorem hard_excludes {n : ℤ} (hn : n%9=3 ∨ n%9=6) {c : ℤ} (hc : ¬3 ∣ c) (a : ℚ) :
    (n:ℚ) ≠ (c:ℚ)*a^3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn0 : n ≠ 0 := by omega
  have cv : padicValInt 3 c = 0 := padicValInt.eq_zero_of_not_dvd hc
  have h1 : (3:ℤ)^1 ∣ n := by norm_num; omega
  have h2 : ¬(3:ℤ)^2 ∣ n := by norm_num; omega
  have lo := (padicValInt_dvd_iff (p:=3) 1 n).1 h1
  have hi := mt (padicValInt_dvd_iff (p:=3) 2 n).2 h2
  have nv : padicValInt 3 n = 1 := by omega
  intro e
  have cn : (c:ℚ) ≠ 0 := by exact_mod_cast (show c≠0 by intro h; subst c; simp at hc)
  have an : a ≠ 0 := by
    intro h
    rw [h] at e
    simp at e
    exact hn0 e
  have ev := congrArg (padicValRat 3) e
  rw [padicValRat.mul cn (pow_ne_zero _ an), padicValRat.pow, padicValRat.of_int,
    padicValRat.of_int, nv, cv] at ev
  norm_num at ev
  omega

theorem hard_excludes_all_three {n c : ℤ} (hn : n%9=3 ∨ n%9=6)
    (hc : c=1 ∨ c=2 ∨ c=100) (a : ℚ) : (n:ℚ) ≠ (c:ℚ)*a^3 := by
  apply hard_excludes hn
  rcases hc with rfl|rfl|rfl <;> decide

end ThreeCubesResearch.MonomialCubeClasses
