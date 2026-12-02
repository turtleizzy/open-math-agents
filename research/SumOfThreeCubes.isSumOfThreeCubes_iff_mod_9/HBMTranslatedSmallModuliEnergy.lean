import HBMTranslatedHighDenominator
import HBMTranslatedIntegerCube

/-! The contribution to (5.3) from all unreduced rational vectors whose
simultaneous reduced denominator is small. The denominator enlargement
and the complete τ(n) multiplicity are retained. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSmallModuliEnergy
open Finset HBMTranslatedFareyCluster HBMTranslatedIntegerCube HBMTranslatedFrequencyReduction
  HBMTranslatedHighDenominator HBMTranslatedPrimitiveTriples

theorem small {c N M : ℕ} (cp : 0<c) (np : 0<N) (B : ℕ) (T : Finset Row)
    (valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (region : ∀ w∈T,(reduce (frequency c w)).1≤M)
    (U : Finset Vec) (a : Vec→ℂ) (E : ℝ)
    (bound : ∀ u : Row, 0<u.1 → u.1≤M → (∀ i,u.2 i<u.1) →
      ‖∑ v ∈ U,a v*ip u v‖≤E) :
    (∑ w ∈ T,(w.1.divisors.card:ℝ)/(w.1:ℝ)^2*‖∑ v ∈ U,a v*ip (frequency c w) v‖^2) ≤
      ((5:ℝ)*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/N)*(M:ℝ)^4*E^2 := by
  classical
  let r (w : Row) := reduce (frequency c w)
  let out := T.image r
  let mag (w : Row) := ‖∑ v ∈ U,a v*ip w v‖
  let f (n : ℕ) := (n.divisors.card:ℝ)/(n:ℝ)^2
  let A := (5:ℝ)*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/N
  have nn := HBMTranslatedReducedWeight.harmonic_nonneg (c*B)
  have ap : 0≤A := by dsimp only [A];positivity
  have hp (w) (hw : w∈T) : 0<(frequency c w).1 := Nat.mul_pos cp (np.trans (valid _ hw).1)
  have ok (u) (hu : u∈out) : 0<u.1 ∧ u.1≤M ∧ ∀ i,u.2 i<u.1 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.1 hu
    exact ⟨reduced_pos (hp _ hw),region _ hw,reduced_lt (valid _ hw).2.2⟩
  have card : out.card≤M^4 := by
    let C := Icc 1 M ×ˢ (Fintype.piFinset fun (_:Fin 3) => range M)
    have subset : out⊆C := by
      intro u hu
      have h := ok u hu
      exact mem_product.2 ⟨mem_Icc.2 ⟨h.1,h.2.1⟩,Fintype.mem_piFinset.2 fun i =>
        mem_range.2 ((h.2.2 i).trans_le h.2.1)⟩
    apply (card_le_card subset).trans
    simp [C];ring_nf;rfl
  have weight (u) (hu : u∈out) : (∑ w ∈ T.filter (fun w => r w=u),f w.1)≤A := by
    apply (fiber cp np B T (fun w hw => ⟨(valid _ hw).1,(valid _ hw).2.1⟩) u (ok u hu).1).trans
    have u0 : (0:ℝ)<u.1 := by exact_mod_cast (ok u hu).1
    have nr : (0:ℝ)<N := by exact_mod_cast np
    dsimp only [A]
    rw [div_le_div_iff₀ (mul_pos u0 nr) nr]
    have τ : (u.1.divisors.card:ℝ)≤u.1 := by exact_mod_cast Nat.card_divisors_le_self u.1
    calc
      _ = (5*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)*N)*(u.1.divisors.card:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left τ (by positivity)
      _ = _ := by ring
  have eq (w) (hw : w∈T) : mag (frequency c w)=mag (r w) := by simp only [mag,r,ip_reduce (hp _ hw)]
  calc
    _ = ∑ w ∈ T,f w.1*(mag (r w))^2 := sum_congr rfl (fun w hw => by change f w.1*(mag (frequency c w))^2=_;rw [eq w hw])
    _ = ∑ u ∈ out,(∑ w ∈ T.filter (fun w => r w=u),f w.1)*(mag u)^2 := by
      rw [←sum_fiberwise_of_maps_to (t:=out) (fun w (hw : w∈T) => mem_image_of_mem r hw)]
      apply sum_congr rfl
      intro u _
      rw [sum_mul]
      exact sum_congr rfl (fun w hw => by rw [(mem_filter.1 hw).2])
    _ ≤ ∑ _u ∈ out,A*E^2 := by
      apply sum_le_sum
      intro u hu
      have h := ok u hu
      exact mul_le_mul (weight u hu) (pow_le_pow_left₀ (norm_nonneg _) (bound u h.1 h.2.1 h.2.2) 2)
        (sq_nonneg _) ap
    _ = (out.card:ℝ)*(A*E^2) := by simp
    _ ≤ (M:ℝ)^4*(A*E^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (mul_nonneg ap (sq_nonneg _))
    _ = _ := by ring
#print axioms small
end ThreeCubesResearch.HBMTranslatedSmallModuliEnergy
