import DensityClassification
import DensityExcludedScales

namespace SomuTran.Density.Excluded
open SomuTran.Density Filter Topology

private lemma union_count (P Q : ℕ → Prop) (X : ℕ) :
    propCount (fun n => P n ∨ Q n) X ≤ propCount P X+propCount Q X := by
  classical
  rw [propCount_eq,propCount_eq,propCount_eq]
  have hsub : (Finset.range X).filter (fun n => P n ∨ Q n) ⊆
      (Finset.range X).filter P ∪ (Finset.range X).filter Q := by
    intro k hk
    obtain ⟨hk,hP|hQ⟩ := Finset.mem_filter.mp hk
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk,hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk,hQ⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le ..)

private lemma many_implies_represented {s K n : ℕ} (hK : 1 ≤ K) (h : ManyRepresentations s K n) :
    Represented s n := by
  obtain ⟨S,hS,hw⟩ := h
  obtain ⟨k,hk⟩ := Finset.card_pos.1 (hK.trans hS)
  obtain ⟨p,hp,hpr,he⟩ := hw k hk
  exact ⟨p,k,hp,hpr,he⟩

private theorem many_on_available {s ℓ : ℕ} (hs : 4 ≤ s) (hbad : s%12=0 ∨ s%12=4)
    (hl : ℓ=5 ∨ ℓ=7) (hd : ℓ ∣ s-2) (K : ℕ) :
    Tendsto (fun X : ℕ => (propCount (fun n => ¬Available n ∨ ManyRepresentations s K n) X:ℝ)/X)
      atTop (𝓝 1) := by
  apply density_one_from_periodic
  intro ε hε
  obtain ⟨P,W,A,hW,hdiv,hA,hcert⟩ := period_certificates hs ε hε (max (98*s) K) (by omega)
  let y := 1 + ∑ p ∈ P,p
  let V := ∏ p ∈ P,(p+1)
  refine ⟨W,2*s*(7*y*V)^2+1,A,hW,hA,?_⟩
  intro n hn hrow
  by_cases ha : Available n
  · apply Or.inr
    let Q := goodSubset s n P
    have hQ (p) (hp : p∈Q) := mem_goodSubset.1 hp
    have hprod : ∏ p ∈ Q,p ≤ V := by
      apply (Finset.prod_le_prod' (s:=Q) (f:=fun p : ℕ => p) (g:=fun p => p+1) (by intros;omega)).trans
      exact Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => (hQ p hp).1) (by intros;omega)
    apply many_of_abundance hs hbad hl hd ha (y:=y) (by unfold y;omega) Q
    · intro p hp
      refine ⟨(hQ p hp).2,?_⟩
      have h := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (hQ p hp).1
      dsimp [y]
      omega
    · have hle : 2*s*(7*y*∏p∈Q,p)^2 ≤ 2*s*(7*y*V)^2 := by gcongr
      omega
    · dsimp [Q]
      rw [←goodSubset_periodic (n:=n) hdiv]
      exact hcert _ (Nat.mod_lt _ hW) hrow
  · exact Or.inl ha

private lemma unavailable_density_upper {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (propCount (fun n => ¬Available n) X:ℝ)/X ≤ 1/6+δ := by
  have h := periodic_exception_density (R:=Available) (B:=0) (by decide : 0 < 12)
    ({2,11}:Finset ℕ) (fun n _ h => by simpa [Available] using h) hδ
  norm_num at h ⊢
  exact h

/-- In these excluded polygon families the representable integers, even with any
fixed positive requirement on the number of distinct ordinary indices, have
natural density exactly five sixths. -/
theorem multiplicity_density_five_sixths {s : ℕ} (hs : 4 ≤ s) (hbad : s%12=0 ∨ s%12=4)
    (hdiv : 5 ∣ s-2 ∨ 7 ∣ s-2) {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations s K) X:ℝ)/X) atTop (𝓝 (5/6:ℝ)) := by
  classical
  obtain ⟨ℓ,hl,hd⟩ : ∃ ℓ : ℕ, (ℓ=5 ∨ ℓ=7) ∧ ℓ ∣ s-2 := by
    rcases hdiv with h|h
    · exact ⟨5,Or.inl rfl,h⟩
    · exact ⟨7,Or.inr rfl,h⟩
  have hunion := many_on_available hs hbad hl hd K
  apply tendsto_order.2
  constructor
  · intro c hc
    let δ := (5/6-c)/3
    have hδ : 0 < δ := by dsimp [δ];linarith
    have hU := hunion.eventually (lt_mem_nhds (show 1-δ < 1 by linarith))
    filter_upwards [eventually_ge_atTop (1:ℕ),hU,unavailable_density_upper hδ] with X hX hU hB
    have hx : 0 < (X:ℝ) := by exact_mod_cast hX
    have he : (propCount (fun n => ¬Available n ∨ ManyRepresentations s K n) X:ℝ)/X ≤
        (propCount (fun n => ¬Available n) X:ℝ)/X + (propCount (ManyRepresentations s K) X:ℝ)/X := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hx.le
      exact_mod_cast union_count (fun n => ¬Available n) (ManyRepresentations s K) X
    change 1-δ < (propCount (fun n => ¬Available n ∨ ManyRepresentations s K n) X:ℝ)/X at hU
    dsimp [δ] at *
    linarith
  · intro c hc
    let δ := (c-5/6)/2
    have hδ : 0 < δ := by dsimp [δ];linarith
    filter_upwards [eventually_ge_atTop (1:ℕ),exceptional_lower_density hs hbad hδ] with X hX hE
    have hx : 0 < (X:ℝ) := by exact_mod_cast hX
    have hle : propCount (ManyRepresentations s K) X ≤ (representedBelow s X).card := by
      rw [propCount_eq]
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hlt,hpr⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.2 ⟨hlt,many_implies_represented hK hpr⟩
    have hc0 : (representedBelow s X).card+(exceptionsBelow s X).card=X := by
      unfold representedBelow exceptionsBelow
      simpa using Finset.card_filter_add_card_filter_not (s:=Finset.range X) (p:=Represented s)
    have he : (propCount (ManyRepresentations s K) X:ℝ)/X+((exceptionsBelow s X).card:ℝ)/X ≤ 1 := by
      rw [← add_div,div_le_one hx]
      exact_mod_cast ((Nat.add_le_add_right hle _).trans_eq hc0)
    dsimp [δ] at *
    linarith

/-- The one-summand classification at the library's positive practical and ordinary polygonal
predicates, without a counting threshold parameter. -/
theorem representation_density_five_sixths {s : ℕ} (hs : 4 ≤ s) (hbad : s%12=0 ∨ s%12=4)
    (hdiv : 5 ∣ s-2 ∨ 7 ∣ s-2) :
    Tendsto (fun X : ℕ => ((representedBelow s X).card:ℝ)/X) atTop (𝓝 (5/6:ℝ)) := by
  have he : ManyRepresentations s 1=Represented s := by
    funext n
    apply propext
    refine ⟨many_implies_represented (by decide),?_⟩
    rintro ⟨p,k,hp,hpr,hpk⟩
    exact ⟨{k},by simp,fun i hi => (Finset.mem_singleton.1 hi) ▸ ⟨p,hp,hpr,hpk⟩⟩
  have h := multiplicity_density_five_sixths hs hbad hdiv (by decide : 1 ≤ 1)
  rw [he] at h
  exact h

end SomuTran.Density.Excluded

#print axioms SomuTran.Density.Excluded.multiplicity_density_five_sixths
#print axioms SomuTran.Density.Excluded.representation_density_five_sixths
