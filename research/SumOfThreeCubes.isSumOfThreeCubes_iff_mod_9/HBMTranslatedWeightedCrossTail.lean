import HBMTranslatedCrossTail
import HBMTranslatedIdealVariableLoss
import HBMTranslatedVariableLoss

/-! Weighted Möbius tail in the Type II geometric reduction. The ordinary
divisor weights arise by counting *both* rational moduli for every wedge
content. Ideal-divisor weights may be taken in any fixed number field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedWeightedCrossTail
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedNormalPlane
  HBMTranslatedIdealCounting HBMTranslatedIdealRefinement Filter
open scoped Matrix Classical

def sz (p : Vec×Vec) := content (p.1 ⨯₃ p.2)

theorem multiplicity (A : Finset (ℕ×ℕ)) {m : ℕ} (hm : m≠0) :
    (A.filter fun a => a.1*a.2∣m).card≤ m.divisors.card^2 := by
  have sub : (A.filter fun a => a.1*a.2∣m)⊆m.divisors×ˢm.divisors := by
    intro a ha
    have d := (mem_filter.1 ha).2
    exact mem_product.2 ⟨Nat.mem_divisors.2 ⟨dvd_trans (dvd_mul_right ..) d,hm⟩,
      Nat.mem_divisors.2 ⟨dvd_trans (dvd_mul_left ..) d,hm⟩⟩
  simpa [sq] using card_le_card sub

/-- Estimate including all original pairs of moduli and absolutely valued
coefficients. Each ideal divisor count and the square of the ordinary
divisor count are absorbed at the varying sieve parameter. -/
theorem weighted (K : Type*) [Field K] [NumberField K] {A : ℝ} (ap : 0≤A)
    {ε : ℝ} (ep : 0<ε) : ∀ᶠ X : ℝ in atTop,
    ∀ (T : Finset (ℕ×ℕ)) (P : Finset (Vec×Vec)) (I : Vec→NZ K) (W D : ℕ) (_dp : 0<D)
    (L : ℝ) (_lp : 0≤L) (G : (ℕ×ℕ)→(Vec×Vec)→ℂ)
    (_wt : ∀ a∈T,∀ p∈P,‖G a p‖≤L^2*(divs K (I p.1)).card*(divs K (I p.2)).card)
    (_support : ∀ a∈T,∀ p∈P,G a p≠0 → a.1*a.2∣sz p ∧ D≤a.1*a.2)
    (_non : ∀ p∈P,p.1 ⨯₃ p.2≠0) (_ht : ∀ p∈P,mag p.1≤W ∧ mag p.2≤W)
    (_bound : 2*(W:ℝ)^2≤X^A)
    (_norms : ∀ p∈P,(norm K (I p.1):ℝ)≤X^A ∧ (norm K (I p.2):ℝ)≤X^A),
    (∑ a∈T,∑ p∈P,‖G a p‖) ≤ 16848*L^2*(W:ℝ)^6*X^(ε/(Real.log (Real.log X))^(1/6:ℝ))/D := by
  classical
  have third : 0<ε/3 := by linarith
  filter_upwards [HBMTranslatedIdealVariableLoss.variable_bound K A ap third 1,
    HBMTranslatedVariableLoss.variable_bound A third 2,eventually_gt_atTop (0:ℝ)] with X ideal integer xp
  intro T P I W D dp L lp G wt supp nz ht lim norms
  let Q := P.filter (fun p => D≤ sz p)
  let R := X^((ε/3)/(Real.log (Real.log X))^(1/6:ℝ))
  have rp : 0≤R := (Real.rpow_pos_of_pos xp _).le
  have r3 : R^3=X^(ε/(Real.log (Real.log X))^(1/6:ℝ)) := by
    dsimp only [R];rw [←Real.rpow_mul_natCast xp.le];congr 1;ring
  have card := HBMTranslatedCrossTail.count Q D W dp (fun p h => ht p (mem_filter.1 h).1)
    (fun p h => nz p (mem_filter.1 h).1) (fun p h => (mem_filter.1 h).2)
  have each (p) (hp : p∈Q) : (∑ a∈T,‖G a p‖)≤L^2*R^3 := by
    obtain ⟨pp,_⟩ := mem_filter.1 hp
    have positive : 0< sz p := (content_bounds (nz p pp) (entry_le_mag _)).1
    have mi := HBMTranslatedNormalShell.mag_normal (nz p pp)
    have am := HBMTranslatedNormalShell.magnitude (ht p pp).1 (ht p pp).2 (le_refl (sz p))
    have le : sz p≤2*W^2 := (Nat.le_mul_of_pos_right _ mi).trans am
    have dc : ((sz p).divisors.card:ℝ)^2≤R := integer _ positive ((Nat.cast_le.2 le).trans (by exact_mod_cast lim))
    have i1 : ((divs K (I p.1)).card:ℝ)≤R := by simpa only [pow_one] using ideal _ (norms p pp).1
    have i2 : ((divs K (I p.2)).card:ℝ)≤R := by simpa only [pow_one] using ideal _ (norms p pp).2
    let B := T.filter fun a => a.1*a.2∣sz p
    have bc : (B.card:ℝ)≤R := (by exact_mod_cast multiplicity T positive.ne' : (B.card:ℝ)≤((sz p).divisors.card:ℝ)^2).trans dc
    calc
      _ = ∑ a∈B,‖G a p‖ := by
        apply (sum_subset (filter_subset ..) ?_).symm
        intro a at' h
        have zero : G a p=0 := by by_contra bad;exact h (mem_filter.2 ⟨at',(supp a at' p pp bad).1⟩)
        rw [zero,norm_zero]
      _ ≤ ∑ _a∈B,L^2*R*R := by
        apply sum_le_sum;intro a ha
        exact (wt a (mem_filter.1 ha).1 p pp).trans (by gcongr)
      _ = (B.card:ℝ)*(L^2*R*R) := by simp
      _ ≤ R*(L^2*R*R) := mul_le_mul_of_nonneg_right bc (by positivity)
      _ = L^2*R^3 := by ring
  rw [sum_comm]
  calc
    _ = ∑ p∈Q,∑ a∈T,‖G a p‖ := by
      apply (sum_subset (filter_subset ..) ?_).symm
      intro p hp h;apply sum_eq_zero;intro a ha
      have z : G a p=0 := by
        by_contra bad
        obtain ⟨div,low⟩ := supp a ha p hp bad
        have pos := (content_bounds (nz p hp) (entry_le_mag _)).1
        exact h (mem_filter.2 ⟨hp,low.trans (Nat.le_of_dvd pos div)⟩)
      rw [z,norm_zero]
    _ ≤ ∑ _p∈Q,L^2*R^3 := sum_le_sum each
    _ = (Q.card:ℝ)*(L^2*R^3) := by simp
    _ ≤ (16848*(W:ℝ)^6/D)*(L^2*R^3) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by rw [r3];ring

#print axioms weighted
#print axioms multiplicity
end ThreeCubesResearch.HBMTranslatedWeightedCrossTail
