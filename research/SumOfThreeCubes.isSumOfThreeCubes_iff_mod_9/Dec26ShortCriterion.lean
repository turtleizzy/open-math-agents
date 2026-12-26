import Dec26ShortSign
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A fixed prescription on the signed three-cubes problem. This file
proves a conditional equivalence. The two analytic estimates are arguments,
as is the lower bound in the final sufficient theorem. -/
namespace ThreeCubesResearch.ShortTest
open Finset Filter Topology SumOfThreeCubes

noncomputable def rows (n : ℤ) (T : ℕ) : Finset Entry :=
  open Classical in
  ((Icc (-(T:ℤ)) T) ×ˢ (Icc (-(T:ℤ)) T) ×ˢ Icc (0:ℤ) T).filter (valid n)

theorem exhaust (n : ℤ) (r : Entry) (h : valid n r) :
    ∀ᶠ T in atTop, r ∈ rows n T := by
  classical
  have h0 := h.2.1
  filter_upwards [eventually_ge_atTop r.1.natAbs, eventually_ge_atTop r.2.1.natAbs,
    eventually_ge_atTop r.2.2.natAbs] with T hx hd hv
  simp only [rows,mem_filter,mem_product,mem_Icc]
  exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,h0,by omega⟩,h⟩

noncomputable def cutoff (T : ℕ) : ℕ := ⌊(Real.log (3+(T:ℝ)))^12⌋₊
noncomputable def primes (T : ℕ) : Finset ℕ :=
  (Ioc (cutoff T) (2*cutoff T)).filter Nat.Prime
noncomputable def loss (T : ℕ) : ℝ := (Real.log (2+(cutoff T:ℝ)))⁻¹

theorem loss_pos (T : ℕ) : 0 < loss T :=
  inv_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff T)]))

theorem loss_zero : Tendsto loss atTop (𝓝 0) := by
  have hp : Tendsto cutoff atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    apply (tendsto_pow_atTop (by decide : (12:ℕ)≠0)).comp
    exact Real.tendsto_log_atTop.comp
      ((tendsto_const_nhds (x:=(3:ℝ))).add_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
    ((tendsto_const_nhds (x:=(2:ℝ))).add_atTop (tendsto_natCast_atTop_atTop.comp hp)))

noncomputable def signedTest (n : ℤ) (s : Entry) (T : ℕ) : ℝ :=
  score s (rows n T) (primes T) (loss T)

/-- The two estimates used from the analytic argument. -/
def Bounds (n : ℤ) (s : Entry) : Prop :=
  (∃ B : ℝ, ∀ T, mass (value s) (rows n T) ≤ B) ∧
  ∀ᶠ T in atTop, |signedTest n s T -
    (mass 1 (rows n T)-loss T * mass (value s) (rows n T))| ≤ (loss T)^2

theorem pointwise {n : ℤ} {s : Entry} (h : valid n s)
    (nc : ¬ ∃ a : ℤ, a^3=n) (hb : Bounds n s) :
    IsSumOfThreeCubes n ↔ ∃ᶠ T in atTop, 0 ≤ signedTest n s T := by
  classical
  have he : Estimate n s (rows n) primes loss :=
    ⟨h,fun _ _ hr => (mem_filter.mp hr).2,exhaust n,Eventually.of_forall loss_pos,
      loss_zero,hb.1,hb.2⟩
  rw [show IsSumOfThreeCubes n ↔ ∃ x y z : ℤ, x^3+y^3+z^3=n from by
    constructor <;> rintro ⟨x,y,z,hxyz⟩ <;> exact ⟨x,y,z,hxyz.symm⟩]
  exact score_iff he nc

def Admissible (n : ℤ) : Prop := ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])
def UniformBounds : Prop :=
  ∀ n : ℤ, Admissible n → (¬∃ a : ℤ, a^3=n) → ∀ s, valid n s → Bounds n s
def Lower : Prop :=
  ∀ n : ℤ, Admissible n → (¬∃ a : ℤ, a^3=n) →
    ∃ s, valid n s ∧ ∃ᶠ T in atTop, 0 ≤ signedTest n s T

theorem sufficient (hb : UniformBounds) (hl : Lower) :
    ∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  intro n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
  by_cases nc : ∃ a : ℤ, a^3=n
  · obtain ⟨a,rfl⟩ := nc
    exact ⟨a,0,0,by simp⟩
  obtain ⟨s,hs,hl⟩ := hl n ha nc
  exact (pointwise hs nc (hb n ha nc s hs)).mpr hl

theorem criterion (hb : UniformBounds) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔ Lower := by
  refine ⟨fun h n ha nc => ?_, sufficient hb⟩
  obtain ⟨s,hs⟩ := seed n
  exact ⟨s,hs,(pointwise hs nc (hb n ha nc s hs)).mp ((h n).mpr ha)⟩

end ThreeCubesResearch.ShortTest
