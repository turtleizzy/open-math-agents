import DensitySquareRows
import DensitySquareLifts
import DensityRational

namespace SomuTran.Density
open Filter Topology

private lemma negligible_subset {A B : ℕ → Prop} (h : ∀ n,A n → B n)
    (hb : Tendsto (fun X : ℕ => (propCount B X:ℝ)/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (propCount A X:ℝ)/X) atTop (𝓝 0) := by
  classical
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun X => by positivity)
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hx := Finset.card_le_card (Finset.monotone_filter_right (Finset.range X) (fun n _ => h n))
  simp only [propCount_eq]
  exact_mod_cast hx

private lemma negligible_false {A : ℕ → Prop} (h : ∀ n, ¬A n) :
    Tendsto (fun X : ℕ => (propCount A X:ℝ)/X) atTop (𝓝 0) := by
  classical
  simp [propCount_eq,Finset.filter_false_of_mem (fun n _ => h n)]

private lemma negligible_union (P : Finset ℕ) (R : ℕ → ℕ → Prop)
    (H : ∀ p∈P,Tendsto (fun X : ℕ => (propCount (R p) X:ℝ)/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (propCount (fun n => ∃ p∈P,R p n) X:ℝ)/X) atTop (𝓝 0) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact negligible_false (by simp)
  | @insert p P hp ih =>
    have h1 := H p (Finset.mem_insert_self ..)
    have h2 := ih (fun q hq => H q (Finset.mem_insert_of_mem hq))
    have hh := h1.add h2
    rw [zero_add] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun X => by positivity)
    exact count_cover _ _ _ (by intro n hn; exact (Finset.exists_mem_insert _ _ _).1 hn)

private theorem square_lower_error (P : Finset ℕ) (K : ℕ) :
    Tendsto (fun X : ℕ => (propCount (fun n => squareSeeded P n ∧ ¬ManyRepresentations 4 K n) X:ℝ)/X)
      atTop (𝓝 0) := by
  let F (ℓ n : ℕ) := ¬((Good 4 n ℓ ∧ n%seedPeriod ℓ∈seedRows 4 ℓ) → ManyRepresentations 4 K n)
  apply negligible_subset (B:=fun n => ∃ ℓ∈P,F ℓ n)
  · rintro n ⟨⟨ℓ,hℓ,hs⟩,hh⟩
    exact ⟨ℓ,hℓ,fun h => hh (h hs)⟩
  apply negligible_union
  intro ℓ _
  by_cases pl : ℓ.Prime
  · exact negligible_complement (square_seed_almost_all pl K)
  · exact negligible_false (fun n hn => hn fun h => (pl h.1.1).elim)

private theorem square_upper_error (P : Finset ℕ) {K : ℕ} (hK : 1≤K) :
    Tendsto (fun X : ℕ => (propCount (fun n =>
      (∃ ℓ∈P, Good 4 n ℓ) ∧ ManyRepresentations 4 K n ∧ ¬squareSeeded P n) X:ℝ)/X)
      atTop (𝓝 0) := by
  let F (ℓ n : ℕ) := Good 4 n ℓ ∧ ManyRepresentations 4 K n ∧ n%seedPeriod ℓ∉seedRows 4 ℓ
  apply negligible_subset (B:=fun n => ∃ ℓ∈P,F ℓ n)
  · rintro n ⟨⟨ℓ,hℓ,hg⟩,hr,hh⟩
    exact ⟨ℓ,hℓ,hg,hr,fun hs => hh ⟨ℓ,hℓ,hg,hs⟩⟩
  apply negligible_union
  intro ℓ _
  by_cases pl : ℓ.Prime
  · apply negligible_subset (fun n (hn : F ℓ n) => hn.2)
    exact sqrt_count_negligible (large_outside_seed_count (s:=4) (a:=1) (b:=0)
      (by decide) (by decide) (by decide) (by decide) pl hK)
  · exact negligible_false (fun n hn => pl hn.1.1)

/-- Each finite seed union is a lower approximation up to density zero. -/
theorem square_lower_approx (P : Finset ℕ) (K : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, squareSeedFraction P-ε < (propCount (ManyRepresentations 4 K) X:ℝ)/X := by
  have h := (squareSeeded_density P).sub (square_lower_error P K)
  rw [sub_zero] at h
  filter_upwards [(tendsto_order.1 h).1 (squareSeedFraction P-ε) (by linarith)] with X hX
  have hh := count_cover (squareSeeded P) (ManyRepresentations 4 K)
    (fun n => squareSeeded P n ∧ ¬ManyRepresentations 4 K n) (fun n hn =>
      by by_cases hr : ManyRepresentations 4 K n <;> tauto) X
  change squareSeedFraction P-ε < _-_ at hX
  linarith

/-- All remaining represented integers lie, up to density zero, in the classes
without a splitting prime among those in P. -/
theorem square_upper_approx (P : Finset ℕ) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, (propCount (ManyRepresentations 4 K) X:ℝ)/X <
      squareSeedFraction P + (propCount (fun n => ¬∃ ℓ∈P, Good 4 n ℓ) X:ℝ)/X + ε := by
  let R := ManyRepresentations 4 K
  let G (n : ℕ) := ∃ ℓ∈P,Good 4 n ℓ
  let D (n : ℕ) := G n ∧ R n ∧ ¬squareSeeded P n
  have h := (squareSeeded_density P).add (square_upper_error P hK)
  rw [add_zero] at h
  filter_upwards [(tendsto_order.1 h).2 (squareSeedFraction P+ε) (by linarith)] with X hX
  have h1 := count_cover R (squareSeeded P) (fun n => R n ∧ ¬squareSeeded P n) (fun n hn =>
    by by_cases h : squareSeeded P n <;> tauto) X
  have h2 := count_cover (fun n => R n ∧ ¬squareSeeded P n) (fun n => ¬G n) D (fun n hn =>
    by by_cases hg : G n <;> simp_all [D]) X
  change (propCount (squareSeeded P) X:ℝ)/X+(propCount D X:ℝ)/X < squareSeedFraction P+ε at hX
  change (propCount R X:ℝ)/X < squareSeedFraction P+(propCount (fun n => ¬G n) X:ℝ)/X+ε
  linarith

private theorem rare_no_split {ε : ℝ} (hε : 0<ε) :
    ∃ P : Finset ℕ, ∀ᶠ X : ℕ in atTop, (propCount (fun n => ¬∃ ℓ∈P,Good 4 n ℓ) X:ℝ)/X ≤ ε := by
  classical
  have he : 0<ε/2 := by positivity
  obtain ⟨P,W,A,hW,hdiv,hA,hr⟩ := period_certificates (s:=4) (by decide) (ε/2) he 2 (by decide)
  refine ⟨P,?_⟩
  have hrow (n : ℕ) (_ : 0≤n) (hn : n%W∉A) : ∃ ℓ∈P,Good 4 n ℓ := by
    by_contra! hg
    have hempty : goodSubset 4 n P = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp =>
      hg p (mem_goodSubset.1 hp).1 (mem_goodSubset.1 hp).2
    have hh := hr _ (Nat.mod_lt _ hW) hn
    rw [goodSubset_periodic hdiv,hempty] at hh
    norm_num at hh
  filter_upwards [periodic_exception_density hW A hrow he] with X hX
  have hfrac : (A.card:ℝ)/W ≤ ε/2 := (div_le_iff₀ (by exact_mod_cast hW)).2 hA
  linarith

/-- The count of sums of a positive practical number and a square has a natural
density. Every fixed positive multiplicity of distinct square indices has the same density. -/
theorem square_multiplicity_density {K : ℕ} (hK : 1≤K) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations 4 K) X:ℝ)/X) atTop (𝓝 squareDensity) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨_,⟨P,rfl⟩,hP⟩ := exists_lt_of_lt_csSup (Set.range_nonempty squareSeedFraction) hc
    have he : 0 < (squareSeedFraction P-c)/2 := by linarith
    filter_upwards [square_lower_approx P K he] with X hX
    linarith
  · intro c hc
    have he : 0<(c-squareDensity)/3 := by linarith
    obtain ⟨P,hP⟩ := rare_no_split he
    filter_upwards [square_upper_approx P hK he,hP] with X hX hn
    have hh := squareSeedFraction_le P
    linarith

/-- The source polygonal sequence of order four consists of the ordinary squares. -/
lemma polygonal_four_eq (k : ℕ) : Nat.polygonalNumber 4 k=k^2 := by
  rw [←ordinary_eq_polygonalNumber (by decide : 4 ≤ 4)]
  have h := ordinary_even (s:=4) (a:=1) (b:=0) (by decide) (by decide) (by decide) k
  simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,sub_zero] at h
  exact_mod_cast h

open scoped Classical in
/-- The ordinary sumset of squares and positive practical numbers has this same density. -/
theorem square_representation_density :
    Tendsto (fun X : ℕ => (((Finset.range X).filter fun n =>
      ∃ p k : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+k^2).card:ℝ)/X) atTop (𝓝 squareDensity) := by
  have he : ManyRepresentations 4 1=(fun n => ∃ p k : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+k^2) := by
    funext n
    apply propext
    constructor
    · rintro ⟨S,hS,hrep⟩
      obtain ⟨k,hk⟩ := Finset.card_pos.1 hS
      obtain ⟨p,hp,hpr,h⟩ := hrep k hk
      exact ⟨p,k,hp,hpr,by simpa only [polygonal_four_eq] using h⟩
    · rintro ⟨p,k,hp,hpr,h⟩
      exact ⟨{k},by simp,fun i hi => (Finset.mem_singleton.1 hi) ▸ ⟨p,hp,hpr,by rwa [polygonal_four_eq]⟩⟩
  have h := square_multiplicity_density (by decide : 1≤1)
  simpa only [he,propCount_eq] using h

end SomuTran.Density
#print axioms SomuTran.Density.square_multiplicity_density
#print axioms SomuTran.Density.square_representation_density
