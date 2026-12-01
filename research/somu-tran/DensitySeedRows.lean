import DensityPracticalSeed
import DensityRows

namespace SomuTran.Density

/-- Finite decision procedure for the source predicate on a fixed integer. -/
def practicalTest (c : ℕ) : Bool :=
  decide (Finset.range (c+1) ⊆ c.divisors.powerset.image (fun S => ∑ i∈S,i))

lemma practicalTest_iff (c : ℕ) : practicalTest c=true ↔ Nat.IsPractical c := by
  rw [practicalTest,decide_eq_true_eq]
  constructor
  · intro h m hm
    obtain ⟨S,hS,hsum⟩ := Finset.mem_image.1 (h (Finset.mem_range.2 (by omega : m<c+1)))
    exact ⟨S,Finset.mem_powerset.1 hS,hsum.symm⟩
  · intro h m hm
    obtain ⟨S,hS,hsum⟩ := h m (by have := Finset.mem_range.1 hm;omega)
    exact Finset.mem_image.2 ⟨S,Finset.mem_powerset.2 hS,hsum.symm⟩

/-- Computable finite list of possible growing seeds. -/
def seedList (ℓ : ℕ) := (Finset.range ((ℓ-1)^2+1)).filter fun c =>
  0 < c ∧ c.Coprime ℓ ∧ practicalTest c=true ∧ ℓ ≤ (∑ d∈c.divisors,d)+1

lemma mem_seedList {ℓ c : ℕ} :
    c∈seedList ℓ ↔ 0 < c ∧ c ≤ (ℓ-1)^2 ∧ c.Coprime ℓ ∧ Nat.IsPractical c ∧
      ℓ ≤ (∑ d∈c.divisors,d)+1 := by
  simp only [seedList,Finset.mem_filter,Finset.mem_range,practicalTest_iff,Nat.lt_succ_iff]
  tauto

/-- Divisibility-minimal usable seeds suffice: a root modulo any larger seed
also supplies one modulo its smaller divisor. -/
def minimalSeeds (ℓ : ℕ) := (seedList ℓ).filter fun c =>
  ((seedList ℓ).filter fun d => d ∣ c ∧ d<c).card=0

lemma mem_minimalSeeds {ℓ c : ℕ} : c∈minimalSeeds ℓ ↔
    c∈seedList ℓ ∧ ∀ d∈seedList ℓ,d ∣ c → c ≤ d := by
  simp only [minimalSeeds,Finset.mem_filter,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨hc,hh⟩
    exact ⟨hc,fun d hd hdc => le_of_not_gt (fun h => hh d ⟨hd,hdc,h⟩)⟩
  · rintro ⟨hc,hh⟩
    exact ⟨hc,fun d h => (hh d h.1 h.2.1).not_gt h.2.2⟩

private lemma minimal_seed_divides {ℓ c : ℕ} (hc : c∈seedList ℓ) :
    ∃ d∈minimalSeeds ℓ,d ∣ c := by
  have hex : ∃ d, d∈seedList ℓ ∧ d ∣ c := ⟨c,hc,dvd_rfl⟩
  obtain ⟨hmem,hdiv⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex,mem_minimalSeeds.2 ⟨hmem,fun d hd hdc =>
    Nat.find_min' hex ⟨hd,hdc.trans hdiv⟩⟩,hdiv⟩

/-- The least common multiple of the divisibility-minimal seeds; it is 1 for an empty list. -/
def seedPeriod (ℓ : ℕ) := (minimalSeeds ℓ).lcm id

lemma seedPeriod_pos (ℓ : ℕ) : 0 < seedPeriod ℓ := Nat.pos_of_ne_zero
  (Finset.lcm_ne_zero_iff.2 fun _ hc => (mem_seedList.1 (mem_minimalSeeds.1 hc).1).1.ne')

/-- Exactly the residues containing a polygonal congruence modulo some growing seed. -/
def seedRows (s ℓ : ℕ) := (Finset.range (seedPeriod ℓ)).filter fun n =>
  ∃ c∈minimalSeeds ℓ, ∃ k∈Finset.range c, Nat.polygonalNumber s k ≡ n [MOD c]

lemma mem_seedRows_mod {s ℓ n : ℕ} :
    n%seedPeriod ℓ ∈ seedRows s ℓ ↔
      ∃ c∈minimalSeeds ℓ, ∃ k<c, Nat.polygonalNumber s k ≡ n [MOD c] := by
  have hW := seedPeriod_pos ℓ
  have hdiv {c} (hc : c∈minimalSeeds ℓ) : c ∣ seedPeriod ℓ := Finset.dvd_lcm hc
  simp only [seedRows,Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hW,true_and]
  constructor
  · rintro ⟨c,hc,k,hk,he⟩
    exact ⟨c,hc,k,hk,he.trans (Nat.mod_mod_of_dvd n (hdiv hc))⟩
  · rintro ⟨c,hc,k,hk,he⟩
    exact ⟨c,hc,k,hk,he.trans (show n%seedPeriod ℓ ≡ n [MOD c] from Nat.mod_mod_of_dvd n (hdiv hc)).symm⟩

lemma even_poly_cast {s a b : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a) (hB : s-4=2*b)
    (hab : a=b+1) (m k : ℕ) :
    (Nat.polygonalNumber s k:ZMod m)=(a:ZMod m)*(k:ZMod m)^2-b*k := by
  rw [←ordinary_eq_polygonalNumber hs]
  have he := congrArg (fun z : ℤ => (z:ZMod m)) (ordinary_even hA hB (by omega) k)
  push_cast at he
  exact he

/-- A representation with a large practical summand forces membership in the computable
periodic set. Thus all represented values outside it use bounded practical summands. -/
theorem seedRow_of_large_practical {s a b ℓ n m k : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a)
    (hB : s-4=2*b) (hab : a=b+1) (hp : ℓ.Prime) (hm : ℓ-1 ≤ m)
    (hpr : Nat.IsPractical m) (he : n=m+Nat.polygonalNumber s k) :
    n%seedPeriod ℓ ∈ seedRows s ℓ := by
  obtain ⟨c,hc,hsize,hd,hcop,hpc,hsum⟩ := bounded_practical_seed hp hm hpr
  obtain ⟨d,hd',hdc⟩ := minimal_seed_divides (mem_seedList.2 ⟨hc,hsize,hcop,hpc,hsum⟩)
  have hd0 := (mem_seedList.1 (mem_minimalSeeds.1 hd').1).1
  apply mem_seedRows_mod.2
  refine ⟨d,hd',k%d,Nat.mod_lt _ hd0,?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).1
  rw [he,Nat.cast_add,(ZMod.natCast_eq_zero_iff ..).2 (hdc.trans hd),zero_add,
    even_poly_cast hs hA hB hab d (k%d),even_poly_cast hs hA hB hab d k,ZMod.natCast_mod]

end SomuTran.Density

#print axioms SomuTran.Density.seedRow_of_large_practical
