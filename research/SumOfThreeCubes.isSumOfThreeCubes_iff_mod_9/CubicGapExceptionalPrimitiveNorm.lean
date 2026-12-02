import CubicGapExceptionalLocalWindows
import CubicGapExceptionalPolarGerm

/-! The p-adic value of the exceptional level at the primitive integer
representative is exactly its projectively normalized slope value. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalPrimitiveNorm
open CubicGapExceptionalContraction

theorem primitive (p : ℕ) [Fact p.Prime] (s t : ℤ) (cop : IsCoprime s t) :
    max ‖(s:ℚ_[p])‖ ‖(t:ℚ_[p])‖=1 := by
  apply le_antisymm (max_le (Padic.norm_int_le_one _) (Padic.norm_int_le_one _))
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  obtain ⟨a,b,one⟩ := cop
  have ps := Padic.norm_intCast_lt_one_iff.mp h₁
  have pt := Padic.norm_intCast_lt_one_iff.mp h₂
  have bad : (p:ℤ)∣1 := one ▸ dvd_add (dvd_mul_of_dvd_right ps _) (dvd_mul_of_dvd_right pt _)
  have bp : (p:ℤ)≠1 ∧ (p:ℤ)≠ -1 := by
    have pp := (Fact.out : p.Prime).one_lt
    omega
  exact (Int.isUnit_iff.mp (isUnit_of_dvd_one bad)).elim bp.1 bp.2

theorem level_hom {K : Type*} [CommRing K] (a b c d k h s t : K) :
    level a b c d k (h*s) (h*t)=h^3*level a b c d k s t := by dsimp [level,polar]; ring

def reduced {K : Type*} [NormedField K] (a b c d k z : K) : ℝ :=
  ‖level a b c d k z 1‖/(max ‖z‖ 1)^3

theorem reduced_cont {K : Type*} [NormedField K] (a b c d k : K) :
    Continuous (reduced a b c d k) := by
  unfold reduced level polar
  fun_prop (disch := intro x; positivity)

theorem eq_reduced (p : ℕ) [Fact p.Prime] (a b c d k s t : ℤ) (cop : IsCoprime s t) (tn : t≠0) :
    ‖((level a b c d k s t:ℤ):ℚ_[p])‖=reduced (a:ℚ_[p]) b c d k ((s:ℚ_[p])/t) := by
  have tn' : (t:ℚ_[p])≠0 := by exact_mod_cast tn
  have nt := norm_ne_zero_iff.mpr tn'
  have maxnorm : ‖(t:ℚ_[p])‖*max ‖(s:ℚ_[p])/t‖ 1=1 := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_one,norm_div,mul_div_cancel₀ _ nt]
    exact primitive p s t cop
  have hom := level_hom (a:ℚ_[p]) b c d k t ((s:ℚ_[p])/t) 1
  rw [mul_div_cancel₀ _ tn',mul_one] at hom
  have mapInt : ((level a b c d k s t:ℤ):ℚ_[p])=level (a:ℚ_[p]) b c d k s t := by dsimp [level,polar]; push_cast; rfl
  rw [mapInt,hom,norm_mul,norm_pow]
  apply (eq_div_iff (pow_ne_zero 3 (by positivity : max ‖(s:ℚ_[p])/t‖ 1≠0))).mpr
  calc
    _ = (‖(t:ℚ_[p])‖*max ‖(s:ℚ_[p])/t‖ 1)^3*‖level (a:ℚ_[p]) b c d k ((s:ℚ_[p])/t) 1‖ := by ring
    _ = _ := by rw [maxnorm]; simp

#print axioms primitive
#print axioms eq_reduced
end ThreeCubesResearch.CubicGapExceptionalPrimitiveNorm
