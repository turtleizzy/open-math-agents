import A167485.Residues
import Mathlib.Tactic

namespace A167485

open Finset

theorem subset_sum_disjoint {P Q : Finset ℕ} {a b : ℕ} (dis : Disjoint P Q)
    (ha : a ∈ P.subsetSum) (hb : b ∈ Q.subsetSum) : a+b ∈ (P ∪ Q).subsetSum := by
  obtain ⟨U,hU,rfl⟩ := mem_subsetSum_iff.mp ha
  obtain ⟨V,hV,rfl⟩ := mem_subsetSum_iff.mp hb
  exact mem_subsetSum_iff.mpr ⟨U ∪ V, union_subset_union hU hV, sum_union (dis.mono hU hV)⟩

private theorem bounded_subset_of_steps {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (v : ι → ℕ) (L : ℕ) (hv : ∀ i ∈ I, v i ≤ L+1) :
    ∀ t ≤ L + ∑ i ∈ I, v i, ∃ l ≤ L, ∃ J ⊆ I, t = l + ∑ i ∈ J, v i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    intro t ht
    rw [sum_insert hi] at ht
    specialize ih (fun k hk => hv k (mem_insert_of_mem hk))
    by_cases h : t ≤ L + ∑ j ∈ I, v j
    · obtain ⟨l,hl,J,hJ,hidx⟩ := ih t h
      exact ⟨l,hl,J,hJ.trans (subset_insert ..),hidx⟩
    · have he := hv i (mem_insert_self ..)
      obtain ⟨l,hl,J,hJ,hidx⟩ := ih (t-v i) (by omega)
      refine ⟨l,hl,insert i J,insert_subset_insert _ hJ,?_⟩
      rw [sum_insert (fun h => hi (hJ h))]
      omega

theorem extend_pairs {ι : Type*} [DecidableEq ι] (I : Finset ι) (low high v : ι → ℕ)
    (P : Finset ℕ) (a d L : ℕ) (base : ∀ t ≤ L, a+d*t ∈ P.subsetSum)
    (step : ∀ i ∈ I, high i = low i + d*v i) (hsize : ∀ i ∈ I, v i ≤ L+1)
    (il : Set.InjOn low I) (ih : Set.InjOn high I)
    (cross : Disjoint (I.image low) (I.image high))
    (free : Disjoint P (I.image low ∪ I.image high)) :
    ∀ t ≤ L + ∑ i ∈ I, v i,
      a + (∑ i ∈ I, low i) + d*t ∈ (P ∪ (I.image low ∪ I.image high)).subsetSum := by
  classical
  intro t ht
  obtain ⟨l,hl,J,hJ,rfl⟩ := bounded_subset_of_steps I v L hsize t ht
  let U := (I \ J).image low
  let V := J.image high
  have hd : Disjoint U V := cross.mono (image_mono _ sdiff_subset) (image_mono _ hJ)
  have hsum : (∑ p ∈ U ∪ V, p) = (∑ i ∈ I, low i) + d*(∑ i ∈ J, v i) := by
    rw [sum_union hd, Finset.sum_image (il.mono (by exact sdiff_subset)), Finset.sum_image (ih.mono (by exact hJ))]
    have heq : (∑ i ∈ J, high i) = ∑ i ∈ J, (low i + d*v i) :=
      sum_congr rfl (fun i hi => step i (hJ hi))
    rw [heq,sum_add_distrib, ← mul_sum, ← add_assoc, sum_sdiff hJ]
  have hpairs : (∑ i ∈ I, low i) + d*(∑ i ∈ J, v i) ∈ (I.image low ∪ I.image high).subsetSum :=
    mem_subsetSum_iff.mpr ⟨U ∪ V, union_subset_union (image_mono _ sdiff_subset) (image_mono _ hJ),hsum⟩
  convert subset_sum_disjoint free (base l hl) hpairs using 1
  ring

theorem fill_residues {d : ℕ} [NeZero d] (P R : Finset ℕ) (a L X : ℕ)
    (ap : ∀ t ≤ L, a+d*t ∈ P.subsetSum) (free : Disjoint P R)
    (units : ∀ p ∈ R, p.Coprime d) (size : R.card = d) (bound : ∀ p ∈ R, p ≤ X) :
    ∀ n, a+d*X ≤ n → n ≤ a+d*L → n ∈ (P ∪ R).subsetSum := by
  intro n hlo hhi
  obtain ⟨s,hs,hcon⟩ := subset_sum_residue R units (by omega) ((n : ZMod d)-a)
  have hbound : s ≤ d*X := by
    obtain ⟨V,hV,rfl⟩ := mem_subsetSum_iff.mp hs
    calc
      (∑ i ∈ V, i) ≤ ∑ _i ∈ V, X := sum_le_sum fun i hi => bound i (hV hi)
      _ = V.card*X := by simp
      _ ≤ d*X := Nat.mul_le_mul_right _ (size ▸ card_le_card hV)
  have hle : a+s ≤ n := by omega
  have hcon' : a+s ≡ n [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; rw [hcon]; ring)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hle).mp hcon'
  have he : a+d*t+s=n := by omega
  have hpos := NeZero.pos d
  have hidx : t ≤ L := by
    exact Nat.le_of_mul_le_mul_left (show d*t ≤ d*L by omega) hpos
  exact he ▸ subset_sum_disjoint free (ap t hidx) hs

end A167485
