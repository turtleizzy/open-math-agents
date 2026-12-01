import GoldbachPeaks
import EnergyTheorem

namespace A399669
open Filter Real Topology

/-- A positive proportion of the indices reach any prescribed multiple of
X/log² X, for any fixed number of preceding partitions and in any fixed progression. -/
theorem positive_proportion (L m a : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*X ≤ (richAbove L m a X (A*X/(log X)^2)).card := by
  obtain ⟨M,b,hM,hd,hba,hbig⟩ := refined_mean_unbounded peakRefinement m a hm (8*A)
  let B := meanCoefficient M b
  have hB : 0<B := meanCoefficient_pos M b hM
  obtain ⟨C,hC,hcap⟩ := Energy.second_moment_upper
  have hm0 : (0:ℝ)<M := by exact_mod_cast hM
  have hmean := (previousMass_asymptotic L M b L hM).eventually (lt_mem_nhds (show B/2<B by linarith))
  refine ⟨B^2/(16*C),by positivity,?_⟩
  filter_upwards [hmean,hcap,eventually_ge_atTop (max 2 M)] with X hmass hcap hX
  let W := (X:ℝ)/log X
  let T := A*X/(log X)^2
  let G := ((richAbove L M b X T).card:ℝ)
  have hx : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hx0 : 0<(X:ℝ) := by linarith
  have hlog := log_pos hx
  have hW : 0<W := by dsimp [W];positivity
  have hT : 0≤T := by dsimp [T];positivity
  have hMle : (M:ℝ)≤X := by exact_mod_cast (show M≤X by omega)
  have hquot : ((X/M:ℕ):ℝ)*M≤X := by exact_mod_cast Nat.div_mul_le_self X M
  have hsize : (((X/M+1:ℕ):ℝ)) ≤ 2*X/M := by
    push_cast
    rw [le_div_iff₀ hm0]
    nlinarith
  have hA' : A≤(M:ℝ)*B/8 := by dsimp [B];linarith
  have hlow : B/2*W^2 ≤ previousMass L M b L X := by
    change B/2 < (previousMass L M b L X:ℝ)*(log X/X)^2 at hmass
    have he : (log X/X)^2*W^2=1 := by dsimp [W];field_simp
    have h := mul_le_mul_of_nonneg_right hmass.le (sq_nonneg W)
    rwa [mul_assoc,he,mul_one] at h
  have hsmall : (((X/M+1:ℕ):ℝ))*T ≤ B/4*W^2 := calc
    _ ≤ (2*X/M)*T := mul_le_mul_of_nonneg_right hsize hT
    _ ≤ (2*X/M)*(((M:ℝ)*B/8)*X/(log X)^2) := by dsimp [T];gcongr
    _ = _ := by dsimp [W];field_simp;ring
  obtain ⟨V,hV,hsplit,hcs⟩ := Energy.rich_second_moment L M b X hT
  have hgood : B/4*W^2 ≤ V := by linarith only [hlow,hsmall,hsplit]
  have hh : (B/4*W^2)^2 ≤ G*(C*X^3/(log X)^4) :=
    (pow_le_pow_left₀ (by positivity) hgood 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left (hcap L) (by positivity)))
  have hG : B^2/(16*C)*X ≤ G := by
    have hmult : 0 < C*(X:ℝ)^3/(log X)^4 := by positivity
    apply le_of_mul_le_mul_right (a:=C*(X:ℝ)^3/(log X)^4) _ hmult
    apply le_trans _ hh
    exact le_of_eq (by dsimp [W];field_simp;ring)
  apply hG.trans
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro n hn
  obtain ⟨h,hn,he,hf⟩ := Finset.mem_filter.1 hn
  exact Finset.mem_filter.2 ⟨h,hn,(he.of_dvd hd).trans hba,hf⟩

/-- The literal A399669 count has arbitrarily large normalized values on a
positive lower proportion of indices in every fixed arithmetic progression. -/
theorem source_positive_proportion (m a : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*X ≤ (((Finset.range (X+1)).filter fun n =>
        1<n ∧ n ≡ a [MOD m] ∧ A*X/(log X)^2 <
          (((Finset.range (2*n)).filter fun p => p.Prime ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime).card:ℝ)).card:ℝ) := by
  simpa only [richAbove,newAcross_one,counts] using positive_proportion 1 m a hm A hA

end A399669
#print axioms A399669.positive_proportion
#print axioms A399669.source_positive_proportion
