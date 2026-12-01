import DensityPeriodic
import DensityObstruction

namespace SomuTran.Density

/-- The chosen primes whose nonzero-discriminant condition holds for this residue. -/
noncomputable def goodSubset (s r : ℕ) (P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter (Good s r)

@[simp] lemma mem_goodSubset {s r p : ℕ} {P : Finset ℕ} :
    p∈goodSubset s r P ↔ p∈P ∧ Good s r p := by classical exact Finset.mem_filter

lemma good_periodic {s n p W : ℕ} (hp : p ∣ W) : Good s (n%W) p ↔ Good s n p := by
  have hh : ((n%W:ℕ):ZMod p)=(n:ZMod p) := (ZMod.natCast_eq_natCast_iff ..).2
    (Nat.mod_mod_of_dvd _ hp)
  unfold Good
  rw [hh]

lemma goodSubset_periodic {s n W : ℕ} {P : Finset ℕ} (hd : ∀ p ∈ P, p ∣ W) :
    goodSubset s (n%W) P=goodSubset s n P := by
  ext p
  simp only [mem_goodSubset]
  by_cases hp : p∈P
  · rw [good_periodic (hd p hp)]
  · simp [hp]

/-- The input from the finite prime-product estimate. -/
def PeriodCertificates (s : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 0 < T →
    ∃ (P : Finset ℕ) (W : ℕ) (A : Finset ℕ),
      0 < W ∧ (∀ p ∈ P,p ∣ W) ∧ (A.card:ℝ) ≤ ε*W ∧
      ∀ r < W, r∉A → T*(∏ p ∈ goodSubset s r P,p) ≤ ∏ p ∈ goodSubset s r P,(p+1)

/-- At least K distinct ordinary indices admit positive practical remainders. -/
def ManyRepresentations (s K n : ℕ) : Prop :=
  ∃ S : Finset ℕ, K ≤ S.card ∧
    ∀ k ∈ S, ∃ p : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k

private lemma many_one_iff (s n : ℕ) : ManyRepresentations s 1 n ↔ Represented s n := by
  constructor
  · rintro ⟨S,hS,hh⟩
    obtain ⟨k,hk⟩ := Finset.card_pos.1 hS
    obtain ⟨p,hp,hpr,he⟩ := hh k hk
    exact ⟨p,k,hp,hpr,he⟩
  · rintro ⟨p,k,hp,hpr,he⟩
    refine ⟨{k},by simp,?_⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.1 hi
    exact ⟨p,hp,hpr,he⟩

private theorem many_from_row {s n K : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (P : Finset ℕ) (hlarge : 2*s*(3*(1+∑ p ∈ P,p)*∏ p ∈ P,(p+1))^2 < n)
    (habund : max (18*s) K*(∏ p ∈ goodSubset s n P,p) ≤ ∏ p ∈ goodSubset s n P,(p+1)) :
    ManyRepresentations s K n := by
  let Q := goodSubset s n P
  have hQ (p) (hp : p∈Q) := mem_goodSubset.1 hp
  have hq : 0 < ∏ p ∈ Q,p := Finset.prod_pos fun p hp => (hQ p hp).2.1.pos
  have hbound : ∏ p ∈ Q,(p+1) ≤ ∏ p ∈ Q,(2*p) := by
    apply Finset.prod_le_prod'
    intro p hp
    have := (hQ p hp).2.1.pos
    omega
  rw [Finset.prod_mul_distrib,Finset.prod_const] at hbound
  have HK : K ≤ 2^Q.card := Nat.le_of_mul_le_mul_right
    (((Nat.mul_le_mul_right _ (le_max_right (18*s) K)).trans habund).trans hbound) hq
  have hprod : ∏ p ∈ Q,p ≤ ∏ p ∈ P,(p+1) := by
    apply (Finset.prod_le_prod' (s:=Q) (f:=fun p : ℕ => p) (g:=fun p => p+1) (by intros;omega)).trans
    apply Finset.prod_le_prod_of_subset_of_one_le' (fun i hi => (hQ i hi).1)
    intros
    omega
  obtain ⟨S,hS,hh⟩ := positive_practical_representations hs h0 h4 (y:=1+∑ p ∈ P,p)
    (by omega) Q (fun p hp => ⟨(hQ p hp).2,by
      have hh := Finset.single_le_sum (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i) (hQ p hp).1
      omega⟩) ((by gcongr : 2*s*(3*(1+∑ p ∈ P,p)*∏p∈Q,p)^2 ≤ _).trans_lt hlarge)
    ((Nat.mul_le_mul_right _ (le_max_left (18*s) K)).trans habund)
  exact ⟨S,HK.trans hS,hh⟩

open Filter Topology in
/-- Transfer a finite CRT certificate to natural density one for any fixed
representation multiplicity, using the library's ordinary polygonal numbers. -/
theorem density_many_of_periods {s : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (hperiod : PeriodCertificates s) (K : ℕ) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations s K) X:ℝ)/X) atTop (𝓝 1) := by
  apply density_one_from_periodic
  intro ε hε
  obtain ⟨P,W,A,hW,hd,hA,hr⟩ := hperiod ε hε (max (18*s) K) (by omega)
  refine ⟨W,2*s*(3*(1+∑ p ∈ P,p)*∏ p ∈ P,(p+1))^2+1,A,hW,hA,?_⟩
  intro n hn hgood
  apply many_from_row hs h0 h4 P (by omega)
  rw [← goodSubset_periodic (s:=s) (n:=n) hd]
  exact hr _ (Nat.mod_lt _ hW) hgood

open Filter Topology in
/-- Density-one classification from the finite CRT estimate in all admissible families. -/
theorem density_classification_of_periods {s : ℕ} (hs : 4 ≤ s)
    (cert : s%12 ≠ 0 → s%12 ≠ 4 → PeriodCertificates s) :
    Tendsto (fun X : ℕ => ((representedBelow s X).card:ℝ)/X) atTop (𝓝 1) ↔
      s%12 ≠ 0 ∧ s%12 ≠ 4 := by
  constructor
  · intro H
    exact ⟨fun h => excluded_not_density_one hs (Or.inl h) H,
      fun h => excluded_not_density_one hs (Or.inr h) H⟩
  · rintro ⟨h0,h4⟩
    have h := density_many_of_periods hs h0 h4 (cert h0 h4) 1
    have he : ManyRepresentations s 1=Represented s := funext fun n => propext (many_one_iff s n)
    rw [he] at h
    exact h

end SomuTran.Density

#print axioms SomuTran.Density.density_many_of_periods
#print axioms SomuTran.Density.density_classification_of_periods
