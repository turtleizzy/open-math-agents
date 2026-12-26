import Dec26ARPrunedList
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination

/-! The signed prime test at a fixed level. The weight assigned to a
single square is independent of the size of the box. -/
namespace ThreeCubesResearch.ShortTest
open Dec26ARPrunedList

abbrev Entry := ℤ × ℤ × ℤ

def valid (n : ℤ) (r : Entry) := row n r.1 r.2.1 r.2.2
def value (r : Entry) : ℤ := if r.2.2=0 then 1 else r.2.2
noncomputable def wt (r : Entry) : ℝ := (Real.sqrt (value r : ℝ))⁻¹

/-- A seed for the bias. This construction works even on forbidden levels. -/
theorem seed (n : ℤ) : ∃ r : Entry, valid n r := by
  let x := n-1-3*(|n|+2)
  have xn : x ≤ -2 := by unfold x; cases abs_cases n <;> omega
  have xs : x+1 ≤ n := by unfold x; have := abs_nonneg n; omega
  have eq : (x:ZMod 3)^3=x := (show ∀ t : ZMod 3, t^3=t by decide) _
  have dt : (3:ℤ)∣x^3-x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact sub_eq_zero.mpr eq
  obtain ⟨z,hz⟩ : 3 ∣ n-x^3-1 := by unfold x at dt ⊢; omega
  have hq : x^2 ≤ 4*z+1 := by
    have sq : 1 ≤ x^2 := by nlinarith
    nlinarith [mul_nonneg (show 0≤ -4*x-3 by omega) (sub_nonneg.mpr sq)]
  refine ⟨(x,1,4*z+1), ?_⟩
  change row n x 1 (4*z+1)
  exact ⟨by decide, le_trans (sq_nonneg x) hq, by linear_combination -4*hz,
    show 4*z+1 ≡ (1:ℤ)^2 [ZMOD 4] from Int.modEq_iff_dvd.mpr ⟨-z,by ring⟩, Or.inl hq⟩

theorem value_positive {n : ℤ} {r : Entry} (h : valid n r) : 0 < value r := by
  have h0 := h.2.1
  unfold value
  split <;> omega

theorem weight_positive {n : ℤ} {r : Entry} (h : valid n r) : 0 < wt r := by
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast value_positive h))

noncomputable def mark (j : ℤ) (r : Entry) : ℝ :=
  open Classical in if ∃ u : ℤ, j*value r=u^2 then wt r else 0

noncomputable def mass (j : ℤ) (R : Finset Entry) : ℝ := ∑ r ∈ R, mark j r

noncomputable def signature (j : ℤ) (R : Finset Entry) (p : ℕ) : ℝ :=
  ∑ r ∈ R, wt r * (jacobiSym (j*value r) p:ℝ)

noncomputable def avg (j : ℤ) (R : Finset Entry) (P : Finset ℕ) : ℝ :=
  (∑ p ∈ P, signature j R p) / P.card

theorem mass_lower {n j u : ℤ} {R : Finset Entry}
    (vs : ∀ r ∈ R, valid n r) {r : Entry} (mem : r ∈ R)
    (hit : j*value r=u^2) : wt r ≤ mass j R := by
  classical
  have h : ∀ s ∈ R, 0 ≤ mark j s := by
    intro s hs
    unfold mark
    split
    · exact (weight_positive (vs s hs)).le
    · exact le_rfl
  simpa only [mass, mark, if_pos (show ∃ z : ℤ, j*value r=z^2 from ⟨u,hit⟩)] using
    (Finset.single_le_sum h mem)

theorem no_hit {n : ℤ} (missing : ¬ ∃ x y z : ℤ, x^3+y^3+z^3=n)
    {R : Finset Entry} (vs : ∀ r ∈ R, valid n r) : mass 1 R = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro r hr
  apply if_neg
  rintro ⟨u,hu⟩
  apply missing
  apply (detected_iff n).mp
  right
  by_cases h : r.2.2=0
  · exact ⟨_,_,_,0,vs r hr,by simpa using h⟩
  · exact ⟨_,_,_,u,vs r hr,by simpa [value,h] using hu⟩

theorem hit {n : ℤ} (nc : ¬∃ a : ℤ, a^3=n) (w : ∃ x y z : ℤ, x^3+y^3+z^3=n) :
    ∃ r : Entry, valid n r ∧ ∃ u : ℤ, 1*value r=u^2 := by
  obtain ⟨x,d,v,u,h,e⟩ := ((detected_iff n).mpr w).resolve_left nc
  refine ⟨(x,d,v),h,?_⟩
  by_cases hv : v=0
  · exact ⟨1,by simp [value,hv]⟩
  · exact ⟨u,by simpa [value,hv] using e⟩

end ThreeCubesResearch.ShortTest
