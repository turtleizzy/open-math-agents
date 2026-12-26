import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Selecting one global index from the local denominators on a cyclic orbit.
The elliptic input consists of the predicates Old and Stable below. -/
namespace ThreeCubesResearch.Dec26EndReviewSelection

open Finset

/-- A point of even order 2r on an elliptic curve over a prime field. -/
theorem half_order {p r H : ℤ} (hp : 2 ≤ p) (hr : 2*r ≤ H)
    (hasse : (H-p-1)^2 ≤ 4*p) : r ≤ p := by
  by_contra! h
  have h' : p+1 ≤ H-p-1 := by omega
  nlinarith only [hasse, mul_nonneg (show 0 ≤ (H-p-1)-(p+1) by omega)
    (show 0 ≤ (H-p-1)+(p+1) by omega), mul_nonneg
    (show 0 ≤ p-2 by omega) (show 0 ≤ p by omega)]

variable {D h : ℕ → ℕ}

/-- Each initial denominator prime is either permanent or is avoided
precisely at the odd multiples of h p. Use h p = 1 in the permanent case. -/
def Old (D h : ℕ → ℕ) : Prop :=
  ∀ p ∈ (D 1).primeFactors, 0 < h p ∧
    (if p = 2 then h p ≤ 3 else h p ≤ p ^ (D 1).factorization p) ∧
    ((∀ i : ℕ, 0 < i → p ∣ D i) ∨
      ∀ i : ℕ, 0 < i → (¬ p ∣ D i ↔ h p ∣ i ∧ ¬ 2*h p ∣ i))

/-- The minimum law implies this for every prime missing at the input. -/
def Stable (D : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ D 1 →
    ∀ i k : ℕ, 0 < i → 0 < k → i ∣ k → ∀ a : ℕ, p^a ∣ D i → p^a ∣ D k

def index (D h : ℕ → ℕ) : ℕ := (D 1).primeFactors.lcm h

theorem positive (hold : Old D h) : 0 < index D h := by
  exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun p hp => (hold p hp).1.ne')

theorem size (hD : D 1 ≠ 0) (hold : Old D h) :
    2 * index D h ≤ 3 * D 1 ∧ ((D 1).factorization 2 ≠ 1 → index D h ≤ D 1) := by
  have hi : index D h ≤ ∏ p ∈ (D 1).primeFactors, h p :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp => (hold p hp).1.ne'))
      (lcm_dvd_prod _ _)
  let f (p : ℕ) := p^(D 1).factorization p
  have hf : ∏ p ∈ (D 1).primeFactors, f p = D 1 :=
    (Nat.prod_primeFactors_pow_factorization hD).symm
  have oddBound (p : ℕ) (hp : p ∈ (D 1).primeFactors) (h2 : p ≠ 2) : h p ≤ f p := by
    simpa only [if_neg h2, f] using (hold p hp).2.1
  by_cases ht : 2 ∈ (D 1).primeFactors
  · let S := (D 1).primeFactors.erase 2
    have hS : S.prod h ≤ S.prod f := by
      apply prod_le_prod'
      intro p hp
      exact oddBound p (mem_erase.mp hp).2 (mem_erase.mp hp).1
    have hh : h 2 ≤ 3 := by simpa using (hold 2 ht).2.1
    have h1 : 1 ≤ (D 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization hD).mp (Nat.dvd_of_mem_primeFactors ht)
    have h2 : 2 ≤ f 2 := Nat.le_self_pow (by omega) 2
    have he : S.prod f * f 2 = D 1 := (prod_erase_mul _ f ht).trans hf
    have hg : index D h ≤ S.prod f * 3 :=
      (hi.trans_eq (prod_erase_mul _ h ht).symm).trans (Nat.mul_le_mul hS hh)
    constructor
    · have ht' : S.prod f * 2 ≤ D 1 := (Nat.mul_le_mul_left _ h2).trans_eq he
      omega
    · intro hne
      have h4 : 2^2 ≤ f 2 := Nat.pow_le_pow_right (by decide) (by omega)
      exact hg.trans ((Nat.mul_le_mul_left _ (show 3 ≤ f 2 by omega)).trans_eq he)
  · have hle : index D h ≤ D 1 := by
      apply hi.trans
      refine le_trans ?_ hf.le
      exact prod_le_prod' fun p hp => oddBound p hp (fun e => ht (e ▸ hp))
    omega

/-- Every denominator that drops all the initial primes must be a multiple
of the denominator at the selected index. -/
theorem divides (hD : D 1 ≠ 0) (hold : Old D h) (hs : Stable D)
    {k : ℕ} (hk : 0 < k) (hc : (D 1).Coprime (D k)) :
    index D h ∣ k ∧ D (index D h) ∣ D k := by
  have good (p : ℕ) (hp : p ∈ (D 1).primeFactors) : ¬ p ∣ D k :=
    (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  have hd : index D h ∣ k := by
    apply Finset.lcm_dvd
    intro p hp
    rcases (hold p hp).2.2 with bad|ok
    · exact False.elim (good p hp (bad k hk))
    exact ((ok k hk).mp (good p hp)).1
  refine ⟨hd,(Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_⟩
  intro p a hp ha
  by_cases h1 : p ∣ D 1
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,h1,hD⟩
    rcases (hold p hm).2.2 with bad|ok
    · exact False.elim (good p hm (bad k hk))
    have hnd : ¬ p ∣ D (index D h) := (ok _ (positive hold)).mpr
      ⟨dvd_lcm hm,fun h2 => ((ok k hk).mp (good p hm)).2 (h2.trans hd)⟩
    cases a with
    | zero => simp
    | succ a => exact False.elim (hnd ((dvd_pow_self p (Nat.succ_ne_zero a)).trans ha))
  exact hs p hp h1 _ _ (positive hold) hk hd a ha

theorem single_test (hD : D 1 ≠ 0) (hold : Old D h) (hs : Stable D) :
    (∃ k, 0 < k ∧ D k = 1) ↔ D (index D h) = 1 := by
  constructor
  · rintro ⟨k,hk,h1⟩
    exact Nat.dvd_one.mp ((divides hD hold hs hk (by simp [h1])).2.trans h1.dvd)
  exact fun e => ⟨_,positive hold,e⟩

theorem two_witnesses (hD : D 1 ≠ 0) (hold : Old D h) (hs : Stable D)
    {i k : ℕ} (hi : 0 < i) (hk : 0 < k) (h1 : (D 1).Coprime (D i))
    (h2 : (D 1).Coprime (D k)) (hc : (D i).Coprime (D k)) : D (index D h) = 1 :=
  Nat.eq_one_of_dvd_coprimes hc (divides hD hold hs hi h1).2 (divides hD hold hs hk h2).2

def candidates (D : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  let b := if p = 2 then 3 else p^(D 1).factorization p
  (range (b+1)).filter (fun i => 0 < i ∧ ¬p ∣ D i)

/-- Bounded search on the denominator sequence itself. Returning 1 at
an unavoidable prime cannot give a false positive in the final test. -/
def firstLocal (D : ℕ → ℕ) (p : ℕ) : ℕ :=
  if hc : (candidates D p).Nonempty then (candidates D p).min' hc else 1

def selected (D : ℕ → ℕ) : ℕ := index D (firstLocal D)

theorem recover (H : ∃ h, Old D h) : Old D (firstLocal D) := by
  obtain ⟨h,hold⟩ := H
  intro p hp
  obtain ⟨pos,bound,alt⟩ := hold p hp
  rcases alt with bad|ok
  · have empty : ¬ (candidates D p).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨_,hi',hnd⟩ := mem_filter.mp hi
      exact hnd (bad i hi')
    rw [firstLocal,dif_neg empty]
    refine ⟨by decide,?_,Or.inl bad⟩
    have pp := (Nat.prime_of_mem_primeFactors hp).pos
    split
    · decide
    exact Nat.pow_pos pp
  have mem : h p ∈ candidates D p := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),pos,(ok _ pos).mpr ⟨dvd_refl _,?_⟩⟩
    · split <;> split at bound <;> first | exact bound | contradiction
    exact fun dvd => (show h p < 2*h p by omega).not_ge (Nat.le_of_dvd pos dvd)
  have eq : firstLocal D p = h p := by
    rw [firstLocal,dif_pos (show (candidates D p).Nonempty from ⟨_,mem⟩)]
    refine le_antisymm (min'_le _ _ mem) (le_min' _ _ _ ?_)
    intro i hi
    obtain ⟨_,hi',hnd⟩ := mem_filter.mp hi
    exact Nat.le_of_dvd hi' ((ok i hi').mp hnd).1
  rw [eq]
  exact ⟨pos,bound,Or.inr ok⟩

theorem selected_iff (hD : D 1 ≠ 0) (H : ∃ h, Old D h) (hs : Stable D) :
    0 < selected D ∧ 2 * selected D ≤ 3 * D 1 ∧
      ((∃ k, 0 < k ∧ D k = 1) ↔ D (selected D) = 1) :=
  ⟨positive (recover H), (size hD (recover H)).1, single_test hD (recover H) hs⟩

theorem obstruction (hD : D 1 ≠ 0) (H : ∃ h, Old D h) (hs : Stable D)
    (fail : D (selected D) ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ D (selected D) ∧
      ∀ k, 0 < k → (D 1).Coprime (D k) → p ∣ D k := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd fail
  exact ⟨p,hp,hpd,fun _ hk hc => hpd.trans (divides hD (recover H) hs hk hc).2⟩

theorem pair_sum_bound {s : ℕ} (hD : D 1 ≠ 0) (H : ∃ h, Old D h)
    (hs : s ≠ 0)
    (orders : ∀ p ∈ (D 1).primeFactors, 2 * (D 1).factorization p ≤ s.factorization p) :
    D 1 ^ 2 ∣ s ∧ 4 * selected D ^ 2 ≤ 9 * s := by
  have hd : D 1 ^ 2 ∣ s := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hD) hs).mp
    intro p pp
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases h : p ∣ D 1
    · exact orders p (Nat.mem_primeFactors.mpr ⟨pp,h,hD⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd h]
  have hle : 2 * selected D ≤ 3 * D 1 := (size hD (recover H)).1
  have hsq := Nat.pow_le_pow_left hle 2
  rw [mul_pow,mul_pow] at hsq
  exact ⟨hd,hsq.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hs) hd))⟩

end ThreeCubesResearch.Dec26EndReviewSelection

#print axioms ThreeCubesResearch.Dec26EndReviewSelection.half_order
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.positive
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.size
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.divides
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.single_test
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.two_witnesses
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.recover
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.selected_iff
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.obstruction
#print axioms ThreeCubesResearch.Dec26EndReviewSelection.pair_sum_bound
