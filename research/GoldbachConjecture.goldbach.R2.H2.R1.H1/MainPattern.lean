import MainFiniteWeights
import Cutoff

/-! A finite lower bound for the signed short-divisor main term. A common prime
factor charges a positive removed weight in full. A negative removed weight may
be assigned to a single divisor of its index. This turns the contribution of
the large prime factors of an individual input into one scalar bound per prime. -/

namespace OMA.GoldbachMainTerm
open Finset

/-- The selected divisor of a negative term can be arbitrary. -/
def divisorCharge (w : ℤ) (d owner p : ℕ) : ℤ :=
  if 0 ≤ w then (if p ∣ d then w else 0) else (if p = owner then w else 0)

theorem removed_le_charge (Q : Finset ℕ) (w : ℤ) (d owner : ℕ) (hw : owner ∣ d) :
    (if ∃ p ∈ Q, p ∣ d then w else 0) ≤ ∑ p ∈ Q, divisorCharge w d owner p := by
  by_cases h : 0 ≤ w
  · simp only [divisorCharge, if_pos h]
    have hnn (p : ℕ) (_ : p ∈ Q) : 0 ≤ (if p ∣ d then w else 0) := by split <;> omega
    split_ifs with he
    · obtain ⟨p, hp, hpd⟩ := he
      simpa [hpd] using (single_le_sum hnn hp)
    · exact sum_nonneg hnn
  · simp only [divisorCharge, if_neg h, sum_ite_eq']
    by_cases ho : owner ∈ Q
    · have hex : ∃ p ∈ Q, p ∣ d := ⟨owner, ho, hw⟩
      simp [hex, ho]
    · simp only [ho, if_false]
      split <;> omega

theorem sum_kept_lower_bound (I Q : Finset ℕ) (w : ℕ → ℤ) (owner : ℕ → ℕ)
    (hw : ∀ d ∈ I, owner d ∣ d) (M : ℤ) (K : ℕ) (hM : 0 ≤ M) (hK : Q.card ≤ K)
    (hcol : ∀ p ∈ Q, ∑ d ∈ I, divisorCharge (w d) d (owner d) p ≤ M) :
    (∑ d ∈ I, w d) - K * M ≤ ∑ d ∈ I.filter (fun d => ¬ ∃ p ∈ Q, p ∣ d), w d := by
  have hrem : (∑ d ∈ I, if ∃ p ∈ Q, p ∣ d then w d else 0) ≤ (K : ℤ)*M := calc
    _ ≤ ∑ d ∈ I, ∑ p ∈ Q, divisorCharge (w d) d (owner d) p :=
      sum_le_sum (fun d hd => removed_le_charge Q (w d) d (owner d) (hw d hd))
    _ = ∑ p ∈ Q, ∑ d ∈ I, divisorCharge (w d) d (owner d) p := sum_comm
    _ ≤ ∑ _p ∈ Q, M := sum_le_sum hcol
    _ = (Q.card : ℤ)*M := by simp
    _ ≤ (K : ℤ)*M := by gcongr
  rw [sum_filter]
  have eq : (∑ d ∈ I, w d) = (∑ d ∈ I, if ∃ p ∈ Q, p ∣ d then w d else 0)
      + (∑ d ∈ I, if ¬ ∃ p ∈ Q, p ∣ d then w d else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp_all
  omega

/-- Separate the common factors represented by b from the remaining distinct
prime factors of n. -/
theorem coprime_residual {n b d : ℕ} (hn : n ≠ 0) (hb : b ∣ n) :
    d.Coprime n ↔ d.Coprime b ∧
      ¬ ∃ p ∈ n.primeFactors \ b.primeFactors, p ∣ d := by
  constructor
  · intro h
    refine ⟨h.coprime_dvd_right hb, ?_⟩
    rintro ⟨p,hp,hpd⟩
    have hmem := Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hmem.1,hpd,hmem.2.1⟩) h
  · rintro ⟨h1,h2⟩
    by_contra hh
    obtain ⟨p,hp,hd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    by_cases hpb : p ∣ b
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hpb⟩) h1
    · exact h2 ⟨p,mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩,fun he =>
        hpb (Nat.mem_primeFactors.mp he).2.1⟩,hd⟩

/-- The squarefree small-prime part can be used in the product bound for
the number of unrepresented primes. -/
theorem residual_count_bound {n b t K : ℕ} (hn : 0 < n) (hb : b ∣ n)
    (hs : Squarefree b) (ht : 1 ≤ t)
    (hmin : ∀ p ∈ n.primeFactors \ b.primeFactors, t ≤ p)
    (hmax : n < b*t^(K+1)) : (n.primeFactors \ b.primeFactors).card ≤ K := by
  let Q := n.primeFactors \ b.primeFactors
  have hsub := Nat.primeFactors_mono hb hn.ne'
  have hprod : (∏ p ∈ Q,p) * b = ∏ p ∈ n.primeFactors,p := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact prod_sdiff hsub
  have hpow : t^Q.card ≤ ∏ p ∈ Q,p := by
    simpa using pow_card_le_prod Q (fun p => p) t hmin
  have hle : (∏ p ∈ n.primeFactors,p) ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  by_contra! bad
  change K < Q.card at bad
  have hpow' : t^(K+1) ≤ t^Q.card := Nat.pow_le_pow_right ht (by omega)
  have hh := Nat.mul_le_mul_right b (hpow'.trans hpow)
  rw [hprod, Nat.mul_comm _ b] at hh
  omega

/-- Outside the first six primes the least possible prime factor is 17. -/
theorem residual_ge_seventeen {n : ℕ} (p : ℕ) (hp : p ∈ n.primeFactors \ (n.gcd 30030).primeFactors) :
    17 ≤ p := by
  obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
  obtain ⟨hprime,hdiv,hn⟩ := Nat.mem_primeFactors.mp hp1
  have hnd : ¬p ∣ 30030 := by
    intro hp3
    exact hp2 (Nat.mem_primeFactors.mpr ⟨hprime,Nat.dvd_gcd hdiv hp3,(Nat.gcd_pos_of_pos_right _ (by decide)).ne'⟩)
  by_contra! h
  interval_cases p <;> norm_num at *

/-- If at most one prime lies below the second threshold, charge the first
factor at 17 and all subsequent factors at 19. -/
theorem residual_count_refined {n b K : ℕ} (hn : 0 < n) (hb : b ∣ n) (hs : Squarefree b)
    (hmin : ∀ p ∈ n.primeFactors \ b.primeFactors, 17 ≤ p) (hmax : n < b*17*19^K) :
    (n.primeFactors \ b.primeFactors).card ≤ K := by
  let Q := n.primeFactors \ b.primeFactors
  by_contra! bad
  change K < Q.card at bad
  have hq : Q.Nonempty := card_pos.mp (by omega)
  have h19 (q : ℕ) (hq : q ∈ Q) (hne : q ≠ 17) : 19 ≤ q := by
    have hp := (Nat.mem_primeFactors.mp (mem_sdiff.mp hq).1).1
    have h17 := hmin q hq
    by_contra! h
    have he : q = 18 := by omega
    subst q
    norm_num at hp
  have chosen : ∃ p ∈ Q, ∀ q ∈ Q.erase p, 19 ≤ q := by
    by_cases h17 : 17 ∈ Q
    · exact ⟨17,h17,fun q hq => h19 q (mem_erase.mp hq).2 (mem_erase.mp hq).1⟩
    · obtain ⟨p,hp⟩ := hq
      refine ⟨p,hp,fun q hq' => h19 q (mem_erase.mp hq').2 ?_⟩
      exact fun h => h17 (h ▸ (mem_erase.mp hq').2)
  obtain ⟨p,hp,hrest⟩ := chosen
  have h1 : K ≤ (Q.erase p).card := by rw [card_erase_of_mem hp]; omega
  have hbig : 19^K ≤ ∏ q ∈ Q.erase p,q := (Nat.pow_le_pow_right (by decide : 1 ≤ 19) h1).trans
    (pow_card_le_prod _ _ _ hrest)
  have hall : (∏ q ∈ Q,q)*b = ∏ q ∈ n.primeFactors,q := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact prod_sdiff (Nat.primeFactors_mono hb hn.ne')
  have hsmall : 17*19^K ≤ ∏ q ∈ Q,q := by
    rw [← mul_prod_erase Q (fun q => q) hp]
    exact Nat.mul_le_mul (hmin p hp) hbig
  have hle := Nat.mul_le_mul_right b hsmall
  rw [hall] at hle
  have hlim := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  rw [show b*17*19^K = 17*19^K*b by ring] at hmax
  omega

/-- Fixed-point weight with both signs represented in the integers. -/
def signedCoeff (d : ℕ) : ℤ := (gain d : ℤ) - debit d

/-- A lower coefficient valid throughout the cutoff interval [L,U]. -/
def bandCoeff (L d : ℕ) : ℤ :=
  if d ≤ L then signedCoeff d else min (signedCoeff d) 0

theorem score_difference (n D : ℕ) :
    (laneScore n D : ℤ) - debitSum D = ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n), signedCoeff d := by
  unfold laneScore debitSum signedCoeff
  push_cast
  rw [← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp

theorem band_le_score {n D L U : ℕ} (hL : L ≤ D) (hU : D ≤ U) :
    (∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime n), bandCoeff L d) ≤ (laneScore n D : ℤ) - debitSum D := by
  rw [score_difference]
  have he : ((Icc 1 U).filter fun d => d.Coprime n).filter (· ≤ D) = (Icc 1 D).filter (fun d => d.Coprime n) := by
    ext d
    simp
    omega
  rw [← he]
  conv_rhs => rw [sum_filter]
  apply sum_le_sum
  intro d _
  unfold bandCoeff
  split_ifs <;> first | exact min_le_left .. | exact min_le_right .. | omega

/-- A lower interval total and an upper bound on one prime's charge certify the
literal signed main term throughout the interval. -/
theorem main_term_of_band {n D b L U K : ℕ} (hn : 0 < n) (hb : b ∣ n)
    (hL : L ≤ D) (hU : D ≤ U) (owner : ℕ → ℕ)
    (howner : ∀ d ∈ Icc 1 U, owner d ∣ d)
    (M : ℤ) (hM : 0 ≤ M) (hK : (n.primeFactors \ b.primeFactors).card ≤ K)
    (hcol : ∀ p ∈ n.primeFactors \ b.primeFactors,
      ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b),
        divisorCharge (bandCoeff L d) d (owner d) p ≤ M)
    (hmargin : (GoldbachFinite.scale : ℤ) + K*M <
      ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b), bandCoeff L d) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  have hg := sum_kept_lower_bound ((Icc 1 U).filter fun d => d.Coprime b)
    (n.primeFactors \ b.primeFactors) (bandCoeff L) owner
    (fun d hd => howner d (mem_filter.mp hd).1) M K hM hK hcol
  have he : (((Icc 1 U).filter fun d => d.Coprime b).filter
      fun d => ¬∃ p ∈ n.primeFactors \ b.primeFactors, p ∣ d) =
        (Icc 1 U).filter (fun d => d.Coprime n) := by
    ext d
    simp only [mem_filter, coprime_residual hn.ne' hb, and_assoc]
  rw [he] at hg
  have hle := band_le_score (n:=n) hL hU
  apply main_term_from_score
  omega

theorem sum_over_multiples {U p : ℕ} (hp : 0 < p) (f : ℕ → ℤ)
    (hz : ∀ d ∈ Icc 1 U, ¬ p ∣ d → f d = 0) :
    ∑ d ∈ Icc 1 U, f d = ∑ k ∈ Icc 1 (U / p), f (k*p) := by
  have hfilter : ∑ d ∈ (Icc 1 U).filter (p ∣ ·), f d = ∑ d ∈ Icc 1 U, f d :=
    sum_subset (filter_subset _ _) (by
      intro d hd hh
      exact hz d hd (fun hpd => hh (mem_filter.mpr ⟨hd,hpd⟩)))
  rw [← hfilter]
  apply sum_bij' (fun d _ => d/p) (fun k _ => k*p)
  · intro d hd
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp,Nat.div_le_div_right h2⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) hp,(Nat.le_div_iff_mul_le hp).mp h2⟩,
      dvd_mul_left p k⟩
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · intro k _
    exact Nat.mul_div_cancel _ hp
  · intro d hd
    rw [Nat.div_mul_cancel (mem_filter.mp hd).2]

def primeColumn (w : ℕ → ℤ) (owner : ℕ → ℕ) (b U p : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 (U/p), if (k*p).Coprime b then divisorCharge (w (k*p)) (k*p) (owner (k*p)) p else 0

theorem primeColumn_eq (w : ℕ → ℤ) (owner : ℕ → ℕ) (b U p : ℕ) (hp : 0 < p)
    (ho : ∀ d ∈ Icc 1 U, owner d ∣ d) :
    ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b), divisorCharge (w d) d (owner d) p =
      primeColumn w owner b U p := by
  rw [sum_filter]
  apply sum_over_multiples hp
  intro d hd hpd
  have hne : p ≠ owner d := fun h => hpd (h ▸ ho d hd)
  simp [divisorCharge,hpd,hne]

#print axioms primeColumn_eq
#print axioms main_term_of_band
#print axioms sum_kept_lower_bound
#print axioms residual_count_bound
end OMA.GoldbachMainTerm
