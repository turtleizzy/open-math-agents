import CubicGapExceptionalGoodPart
import CubicGapExceptionalHeight

/-! The full good part of the exceptional cubic level grows cubically
with the height of primitive shifts in one fixed set of local windows. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalLevelMass
open CubicGapExceptionalContraction CubicGapExceptionalHeight CubicGapExceptionalPrimitiveNorm
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem arch (a b c d k s t : ℤ) (tn : t≠0) :
    |((level a b c d k s t:ℤ):ℝ)|=reduced (a:ℝ) b c d k ((s:ℝ)/t)*(height s t:ℝ)^3 := by
  have nt : (t:ℝ)≠0 := by exact_mod_cast tn
  have ht : (height s t:ℝ)=|((t:ℤ):ℝ)| * max |(s:ℝ)/t| 1 := by
    dsimp [height]; push_cast
    rw [mul_max_of_nonneg _ _ (abs_nonneg _),abs_div,mul_div_cancel₀ _ (abs_ne_zero.mpr nt),mul_one]
  have hom := level_hom (a:ℝ) b c d k t ((s:ℝ)/t) 1
  rw [mul_div_cancel₀ _ nt,mul_one] at hom
  have val : ((level a b c d k s t:ℤ):ℝ)=level (a:ℝ) b c d k s t := by dsimp [level,polar]; push_cast; rfl
  rw [val,hom,abs_mul,abs_pow,ht]
  simp only [reduced,Real.norm_eq_abs]
  field_simp [show max |(s:ℝ)/t| 1≠0 by positivity]

theorem mass (a b c d k : ℤ) (S : Finset Nat.Primes) (η : Nat.Primes→ℝ) (ep : ∀ p, 0<η p)
    (θ : ℝ) (pos : 0<θ) :
    ∃ G : ℤ, 0<G ∧ ∀ (s t : ℤ), t≠0 → IsCoprime s t →
      θ≤reduced (a:ℝ) b c d k ((s:ℝ)/t) →
      (∀ p∈S, η p≤reduced (a:ℚ_[p.1]) b c d k ((s:ℚ_[p.1])/t)) →
      ∃ b₀ g : ℕ, (level a b c d k s t).natAbs=b₀*g ∧
        (∀ p∈S, ¬p.1∣g) ∧ (∀ p : Nat.Primes, p.1∣b₀ → p∈S) ∧ (height s t)^3≤G*(g:ℤ) := by
  obtain ⟨B,positive,bounds⟩ := CubicGapExceptionalGoodPart.extract S η ep
  obtain ⟨G,gt⟩ := exists_nat_gt ((B:ℝ)/θ)
  have gp : 0<G := by exact_mod_cast (div_pos (by exact_mod_cast positive) pos).trans gt
  refine ⟨(G:ℤ),by exact_mod_cast gp,?_⟩
  intro s t tn cp real finite
  let L := level a b c d k s t
  have h := arch a b c d k s t tn
  have hp : 0<height s t := (abs_pos.mpr tn).trans_le (le_max_right ..)
  have hpos : 0<(height s t:ℝ)^3 := by exact_mod_cast pow_pos hp 3
  have levelNz : L≠0 := by
    intro zero
    change |(L:ℝ)|=_ at h
    rw [zero,Int.cast_zero,abs_zero] at h
    exact (mul_pos (pos.trans_le real) hpos).ne h
  have pn (p : Nat.Primes) (mem : p∈S) : η p≤‖(L.natAbs:ℚ_[p.1])‖ := by
    have m := eq_reduced p.1 a b c d k s t cp tn
    change η p≤‖(L.natAbs:ℚ_[p.1])‖
    have nc : ‖(L.natAbs:ℚ_[p.1])‖=‖(L:ℚ_[p.1])‖ := by
      rw [←Int.cast_natCast (R:=ℚ_[p.1]) L.natAbs,Int.natCast_natAbs]
      rcases abs_choice L with h|h
      · rw [h]
      · rw [h,Int.cast_neg,norm_neg]
    rw [nc]; exact (finite p mem).trans_eq m.symm
  obtain ⟨b₀,g,e,bound,old,sup⟩ := bounds L.natAbs (Int.natAbs_ne_zero.mpr levelNz) pn
  refine ⟨b₀,g,e,old,sup,?_⟩
  have raw : |(L:ℝ)|=(b₀:ℝ)*g := by exact_mod_cast ((Int.natCast_natAbs L).symm.trans (congrArg ((↑) : ℕ→ℤ) e))
  have h₁ := mul_le_mul_of_nonneg_right real hpos.le
  rw [←h] at h₁
  change θ*(height s t:ℝ)^3≤|(L:ℝ)| at h₁
  rw [raw] at h₁
  have scale : (b₀:ℝ)≤θ*(G:ℝ) :=
    (show (b₀:ℝ)≤B by exact_mod_cast bound).trans (by linarith [(div_lt_iff₀ pos).mp gt])
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg g))
  rw [mul_assoc] at h₂
  exact_mod_cast (le_of_mul_le_mul_left h₂ pos)

#print axioms mass
end ThreeCubesResearch.CubicGapExceptionalLevelMass
