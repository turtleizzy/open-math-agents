import PrimeCount
import Extend

namespace A167485
open Finset

abbrev PrimePairs := List (ℕ × ℕ)

def pairEntries : PrimePairs → List ℕ
  | [] => []
  | (p,q)::xs => p::q::pairEntries xs

def pairOffset (xs : PrimePairs) := (xs.map Prod.fst).sum
def pairWidth (xs : PrimePairs) := (xs.map fun (p,q) => (q-p)/2).sum

def pairCheck : PrimePairs → Bool
  | [] => true
  | (p,q)::xs => decide (q = p+2*((q-p)/2) ∧ (q-p)/2 ≤ pairWidth xs+1) && pairCheck xs

private lemma seed_choices (xs : PrimePairs) (hd : (pairEntries xs).Nodup) (hc : pairCheck xs = true)
    (i : ℕ) (hi : i ≤ pairWidth xs) :
    pairOffset xs+2*i ∈ (pairEntries xs).toFinset.subsetSum := by
  induction xs generalizing i with
  | nil => simp [pairWidth] at hi; simp [pairOffset,pairEntries,hi]
  | cons f xs ih =>
    rcases f with ⟨p,q⟩
    change (p::q::pairEntries xs).Nodup at hd
    obtain ⟨hp,hq'⟩ := List.nodup_cons.mp hd
    obtain ⟨hq,_⟩ := List.nodup_cons.mp hq'
    obtain ⟨hpair,hxs⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨heq,hstep⟩ := of_decide_eq_true hpair
    let step := (q-p)/2
    change step + pairWidth xs ≥ i at hi
    change p+pairOffset xs+2*i ∈ (p::q::pairEntries xs).toFinset.subsetSum
    rw [List.toFinset_cons,List.toFinset_cons]
    have hp' : p ∉ insert q (pairEntries xs).toFinset := by simpa using hp
    have hq' : q ∉ (pairEntries xs).toFinset := by simpa using hq
    have hnd : (pairEntries xs).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
    by_cases h : i ≤ pairWidth xs
    · have hh := subset_sum_insert_add hp'
        (subsetSum_mono (subset_insert q _) (ih hnd hxs i h))
      simpa [Nat.add_assoc] using hh
    · have hi' : i-step ≤ pairWidth xs := by omega
      have hh := subsetSum_mono (subset_insert p _) (subset_sum_insert_add hq' (ih hnd hxs _ hi'))
      have : p+pairOffset xs+2*i = q+(pairOffset xs+2*(i-step)) := by dsimp [step] at *;omega
      rwa [this]

structure SeedStage where
  exponent : ℕ
  extra : ℕ
  pairs : PrimePairs

def SeedStage.base (s : SeedStage) := 2^s.exponent
def SeedStage.level (s : SeedStage) := 2*s.exponent-1
def SeedStage.top (s : SeedStage) := 2^s.level
def SeedStage.threshold (s : SeedStage) := s.top/(4*s.level)
def SeedStage.entries (s : SeedStage) := s.extra :: pairEntries s.pairs
def SeedStage.lo (s : SeedStage) := pairOffset s.pairs+s.extra+1
def SeedStage.hi (s : SeedStage) := s.threshold^2+1

def SeedStage.valid (s : SeedStage) : Bool := decide (
  2 ≤ s.base ∧ 3 ≤ s.level ∧ s.top < s.base^2 ∧ 2*s.base < s.threshold ∧
  2*s.base ≤ s.top ∧ s.entries.Nodup ∧ s.extra%2 = 1 ∧ 2*pairWidth s.pairs ≥ s.extra+4*s.base)
  && pairCheck s.pairs && s.entries.all (fun p => decide (s.base ≤ p ∧ p ≤ 2*s.base))

private theorem abundant_upper_primes (s : SeedStage) (hl : 3 ≤ s.level) (hu : 2*s.base < s.threshold) :
    s.threshold^2 ≤ ∑ q ∈ (Ioc (2*s.base) s.top).filter Nat.Prime, q := by
  let U := s.threshold
  let T := s.top
  let R := (Ioc U T).filter Nat.Prime
  let L := (range U).filter fun i => (i+1).Prime
  have hpi := pi_dyadic s.level hl
  change T ≤ 2*s.level*Nat.primeCounting T at hpi
  have hmul : 4*s.level*U ≤ T := Nat.mul_div_le T (4*s.level)
  have hlpos : 0 < 2*s.level := by omega
  have htw : 2*U ≤ Nat.primeCounting T := by
    apply Nat.le_of_mul_le_mul_left (c:=2*s.level) _ hlpos
    nlinarith only [hpi,hmul]
  have hcard : Nat.primeCounting T ≤ U+R.card := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have sub : T.primesLE ⊆ Icc 1 U ∪ R := by
      intro p hp
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
      by_cases hh : p ≤ U
      · exact mem_union_left _ (mem_Icc.mpr ⟨hp.one_le,hh⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hle⟩,hp⟩)
    exact (card_le_card sub).trans (by simpa using card_union_le (Icc 1 U) R)
  have hR : U ≤ R.card := by omega
  have hsum : U*R.card ≤ ∑ p ∈ R,p := by
    calc
      U*R.card = ∑ _ ∈ R, U := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hsub : R ⊆ (Ioc (2*s.base) T).filter Nat.Prime := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu.trans (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩,hp⟩
  exact (show U^2 ≤ U*R.card by simpa [pow_two] using Nat.mul_le_mul_left U hR).trans
    (hsum.trans (sum_le_sum_of_subset_of_nonneg hsub (by simp)))

/-- A prime subset whose sum, after adding one, is an initial divisor sum. -/
def PrimeSupported (n : ℕ) : Prop := ∃ b T : ℕ, ∃ P : Finset ℕ,
  T < b^2 ∧ (∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p ≤ T) ∧ n-1 ∈ P.subsetSum

theorem seed_stage_covers (s : SeedStage) (valid : s.valid = true) (prime : ∀ p ∈ s.entries, p.Prime)
    (n : ℕ) (hn : s.lo ≤ n) (hhi : n ≤ s.hi) : PrimeSupported n := by
  obtain ⟨left,hbounds⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨hdata,hpair⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨hb,hl,ht,hu,hbt,hnd,ho,hw⟩ := of_decide_eq_true hdata
  let P := s.entries.toFinset
  let W := 2*pairWidth s.pairs-s.extra
  let A := pairOffset s.pairs+s.extra
  have bounds (p : ℕ) (hp : p ∈ P) : s.base ≤ p ∧ p ≤ 2*s.base := by
    exact of_decide_eq_true (List.all_eq_true.mp hbounds p (List.mem_toFinset.mp hp))
  have hW : 2*(2*s.base) ≤ W := by dsimp [W];omega
  have hseed (k : ℕ) (hlo : A ≤ k) (hhi : k ≤ A+W) : k ∈ P.subsetSum := by
    have hnr := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    have hfull : P = insert s.extra (pairEntries s.pairs).toFinset := List.toFinset_cons ..
    rw [hfull]
    dsimp [A,W] at hlo hhi
    let a := pairOffset s.pairs
    by_cases h : (k-a)%2=0
    · have hsize : (k-a)/2 ≤ pairWidth s.pairs := by dsimp [a] at *;omega
      have hh := subsetSum_mono (subset_insert s.extra _) (seed_choices _ hnd' hpair _ hsize)
      rwa [show pairOffset s.pairs+2*((k-a)/2)=k by dsimp [a] at *;omega] at hh
    · have hsize : (k-a-s.extra)/2 ≤ pairWidth s.pairs := by dsimp [a] at *;omega
      have hh := subset_sum_insert_add (p:=s.extra) (by simpa using hnr) (seed_choices _ hnd' hpair _ hsize)
      rwa [show s.extra+(pairOffset s.pairs+2*((k-a-s.extra)/2))=k by dsimp [a] at *;omega] at hh
  let Q := (Ioc (2*s.base) s.top).filter Nat.Prime
  have hq := abundant_upper_primes s hl hu
  have sum := extend_primes P (2*s.base) s.top A W (by omega) hW (fun p hp => (bounds p hp).2) hseed (n-1)
  refine ⟨s.base,s.top,P ∪ Q,ht,?_,sum (by change A+1 ≤ n at hn;omega) ?_⟩
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact ⟨prime _ (List.mem_toFinset.mp h),(bounds p h).1,(bounds p h).2.trans hbt⟩
    · obtain ⟨h',hp'⟩ := mem_filter.mp h
      have h' := mem_Ioc.mp h'
      exact ⟨hp',by omega,h'.2⟩
  · change n ≤ s.threshold^2+1 at hhi
    omega

end A167485
