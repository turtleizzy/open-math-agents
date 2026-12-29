import PolynomialFlexNorm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FieldSimp

/-! Restricted degrees from irreducible factors with a cube root in their residue fields. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K]

private theorem level_power {b r : K} (hb : ∀ a : K, a^3 ≠ b)
    {m : ℕ} (e : r^3=b^m) : 3 ∣ m := by
  have b0 : b ≠ 0 := by
    rintro rfl
    exact hb 0 (by norm_num)
  have r0 : r ≠ 0 := by
    intro z
    exact pow_ne_zero m b0 (by simpa [z] using e.symm)
  let q := r / b^(m/3)
  have q0 : q ≠ 0 := div_ne_zero r0 (pow_ne_zero _ b0)
  have eq : q^3=b^(m%3) := by
    unfold q
    rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ b0)),e,← pow_mul,← pow_add]
    congr 1
    omega
  rcases show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega with h | h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · exact (hb q (by simpa [h] using eq)).elim
  · apply (hb (b/q) _).elim
    rw [h] at eq
    rw [div_pow,div_eq_iff (pow_ne_zero _ q0),eq]
    ring

theorem root_degree {b : K} (hb : ∀ a : K, a^3 ≠ b)
    {f : K[X]} {r : AdjoinRoot f} (h : r^3=algebraMap K (AdjoinRoot f) b) :
    3 ∣ f.natDegree := by
  have deg : Module.finrank K (AdjoinRoot f) = f.natDegree :=
    finrank_quotient_span_eq_natDegree
  apply level_power hb (r:=Algebra.norm K r)
  rw [← map_pow,h,Algebra.norm_algebraMap,deg]

theorem degree_sum {f : K[X]}
    (h : ∀ g : K[X], Irreducible g → g ∣ f → 3 ∣ g.natDegree) :
    3 ∣ f.natDegree := by
  induction f using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h f ih =>
    by_cases h0 : f.natDegree=0
    · simp [h0]
    have hne : f ≠ 0 := by rintro rfl; simp at h0
    obtain ⟨g,hg,q,eq⟩ := exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero h0)
    have hq : q ≠ 0 := by rintro rfl; simp [eq] at hne
    have gn : 0 < g.natDegree := by
      by_contra hh
      have hh : g.natDegree ≤ 0 := le_of_not_gt hh
      obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
      have cn : c ≠ 0 := by rintro rfl; exact hg.ne_zero (by simp [← hc])
      exact hg.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr cn).map C)
    have d : f.natDegree=g.natDegree+q.natDegree := by rw [eq,natDegree_mul hg.ne_zero hq]
    have qd : 3 ∣ q.natDegree := by
      apply ih q (show q.natDegree < f.natDegree by omega)
      intro u hu du
      exact h u hu (du.trans ⟨g,by rw [eq,mul_comm]⟩)
    rw [d]
    exact Nat.dvd_add (h g hg ⟨q,eq⟩) qd

#print axioms root_degree
#print axioms degree_sum

end ThreeCubesResearch.MapThree
