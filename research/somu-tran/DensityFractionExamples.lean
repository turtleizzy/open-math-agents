import DensityRational
import DensityExtraObstruction

namespace SomuTran.Density
open Filter Topology

private def fourSeeds : Finset ℕ := {6,8,20,28}

private lemma four_in_list {ℓ : ℕ} (hl : ℓ=11 ∨ ℓ=13) {c : ℕ} (hc : c∈fourSeeds) :
    c∈seedList ℓ := by
  simp only [fourSeeds,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hl with rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl <;>
    apply Finset.mem_filter.2 <;> rw [Finset.mem_range] <;> decide +kernel

private lemma practical_even {c : ℕ} (hc : 2 ≤ c) (hp : Nat.IsPractical c) : 2 ∣ c := by
  classical
  by_contra he
  obtain ⟨S,hS,hsum⟩ := hp 2 hc
  have hsub : S ⊆ ({1}:Finset ℕ) := by
    intro d hd
    have hle : d ≤ ∑ i ∈ S,i :=
      Finset.single_le_sum (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    have hpos := Nat.pos_of_mem_divisors (hS hd)
    have hne : d ≠ 2 := fun h => he (h ▸ Nat.dvd_of_mem_divisors (hS hd))
    exact Finset.mem_singleton.2 (by omega)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => i) hsub (by simp)
  simp at hh
  omega

private lemma four_cover {ℓ c : ℕ} (hl : ℓ=11 ∨ ℓ=13) (hc : c∈seedList ℓ) :
    ∃ d∈fourSeeds,d ∣ c := by
  obtain ⟨_,_,_,hpr,hs⟩ := mem_seedList.1 hc
  have hc5 : 5 ≤ c := by
    by_contra! hh
    have ht : ∀ i : Fin 5,(∑ d∈(i:ℕ).divisors,d)+1<11 := by decide +kernel
    have := ht ⟨c,hh⟩
    change (∑ d∈c.divisors,d)+1<11 at this
    omega
  have he := practical_even (by omega) hpr
  by_cases h3 : 3 ∣ c
  · exact ⟨6,by decide,show Nat.lcm 2 3 ∣ c from Nat.lcm_dvd he h3⟩
  by_cases h8 : 8 ∣ c
  · exact ⟨8,by decide,h8⟩
  have h4 := (three_or_four_dvd (by omega) hpr).resolve_left h3
  by_cases h5 : 5 ∣ c
  · exact ⟨20,by decide,show Nat.lcm 4 5 ∣ c from Nat.lcm_dvd h4 h5⟩
  by_cases h7 : 7 ∣ c
  · exact ⟨28,by decide,show Nat.lcm 4 7 ∣ c from Nat.lcm_dvd h4 h7⟩
  have := Excluded.small_practical hpr h3 h5 h7 h8
  omega

private lemma four_antichain {c d : ℕ} (hc : c∈fourSeeds) (hd : d∈fourSeeds) (hh : c ∣ d) :
    c=d := by
  simp only [fourSeeds,Finset.mem_insert,Finset.mem_singleton] at hc hd
  rcases hc with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;> norm_num at *

private lemma minimal_eleven_thirteen {ℓ : ℕ} (hl : ℓ=11 ∨ ℓ=13) :
    minimalSeeds ℓ=fourSeeds := by
  ext c
  constructor
  · intro hh
    obtain ⟨hc,hmin⟩ := mem_minimalSeeds.1 hh
    obtain ⟨d,hd,hdc⟩ := four_cover hl hc
    exact le_antisymm (hmin _ (four_in_list hl hd) hdc) (Nat.le_of_dvd (mem_seedList.1 hc).1 hdc) ▸ hd
  · intro hc
    refine mem_minimalSeeds.2 ⟨four_in_list hl hc,?_⟩
    intro d hd hdc
    obtain ⟨e,he,hed⟩ := four_cover hl hd
    rw [←four_antichain he hc (hed.trans hdc)]
    exact Nat.le_of_dvd (mem_seedList.1 hd).1 hed

private lemma period_eleven_thirteen {ℓ : ℕ} (hl : ℓ=11 ∨ ℓ=13) : seedPeriod ℓ=840 := by
  rw [seedPeriod,minimal_eleven_thirteen hl]
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private lemma rows24 : (seedRows 24 11).card=694 := by
  rw [seedRows,period_eleven_thirteen (Or.inl rfl),minimal_eleven_thirteen (Or.inl rfl)]
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private lemma rows28 : (seedRows 28 13).card=694 := by
  rw [seedRows,period_eleven_thirteen (Or.inr rfl),minimal_eleven_thirteen (Or.inr rfl)]
  decide +kernel

private lemma fraction_of_certificate {s ℓ x y : ℕ} (ho : s%2≠1) (hl : Nat.minFac ((s-2)/2)=ℓ)
    (hx : (seedRows s ℓ).card=x) (hy : seedPeriod ℓ=y) : densityFraction s=(x,y) := by
  simp only [densityFraction,if_neg ho,hl,hx,hy]

theorem fraction_twenty_four : densityFraction 24=(694,840) :=
  fraction_of_certificate (ℓ:=11) (by decide) ((by decide : Nat.Prime 11).minFac_eq) rows24 (period_eleven_thirteen (Or.inl rfl))

theorem fraction_twenty_eight : densityFraction 28=(694,840) :=
  fraction_of_certificate (ℓ:=13) (by decide) ((by decide : Nat.Prime 13).minFac_eq) rows28 (period_eleven_thirteen (Or.inr rfl))

/-- Both orders have natural density 347/420 for every fixed positive multiplicity. -/
theorem multiplicity_density_twenty_four_twenty_eight {s K : ℕ} (hs : s=24 ∨ s=28) (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations s K) X:ℝ)/X) atTop (𝓝 (347/420:ℝ)) := by
  have h := multiplicity_density_rational (s:=s) (by omega) hK
  have he : densityFraction s=(694,840) := hs.elim (fun t => t ▸ fraction_twenty_four) (fun t => t ▸ fraction_twenty_eight)
  rw [he] at h
  convert h using 1
  norm_num

end SomuTran.Density

#print axioms SomuTran.Density.multiplicity_density_twenty_four_twenty_eight
