import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1

/-!
Split the weighted progression estimate at one million. Above the cutoff,
the primes discarded by the coprimality filter divide n. Their logarithms
sum to at most log n for each modulus. The total cost is at most n / 125,
leaving 24 n / 125 for the ordinary prime progression estimate.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 1000000 → Even n →
    (∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        |(∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|) ≤ (1 : ℝ) / 5 * n

def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → Even n →
    (∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        |(∑ x ∈ (Finset.range (n + 1)).filter (fun x => Nat.Prime x ∧ Nat.ModEq d x n),
            Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|) ≤ (24 : ℝ) / 125 * n

lemma theta_split {n : ℕ} (hn : 4 ≤ n) (he : Even n) (d : ℕ) :
    (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ d ∣ n - x), Real.log (x : ℝ)) = (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x), Real.log (x : ℝ)) + (∑ p ∈ n.primeFactors.filter (fun p => d ∣ n - p), Real.log (p : ℝ)) := by
  let s := (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ d ∣ n - x)
  have good : s.filter (fun x => Nat.Coprime x n) =
      (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x) := by
    ext x
    simp [s, and_assoc, and_left_comm, and_comm]
  have bad : s.filter (fun x => ¬Nat.Coprime x n) =
      n.primeFactors.filter (fun p => d ∣ n - p) := by
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hp, hd⟩, hc⟩
      exact ⟨⟨hp, by simpa [hp.coprime_iff_not_dvd] using hc, by omega⟩, hd⟩
    · rintro ⟨⟨hp, hx, _⟩, hd⟩
      have hx2 := hp.two_le
      have hb : x ≤ n - 2 := by
        obtain ⟨k, hk⟩ := he
        have hm : x ∣ 2 * k := by simpa [hk, two_mul] using hx
        rcases hp.dvd_or_dvd hm with h | h
        · have := Nat.le_of_dvd (by decide : 0 < 2) h
          omega
        · have := Nat.le_of_dvd (by omega : 0 < k) h
          omega
      exact ⟨⟨⟨by omega, hb⟩, hp, hd⟩, fun hc => hp.coprime_iff_not_dvd.mp hc hx⟩
  rw [← good, ← bad, Finset.sum_filter_add_sum_filter_not]

lemma correction_le_log {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (∑ p ∈ n.primeFactors.filter (fun p => d ∣ n - p), Real.log (p : ℝ)) ≤ Real.log n := by
  calc
    (∑ p ∈ n.primeFactors.filter (fun p => d ∣ n - p), Real.log (p : ℝ)) ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log n := by
      apply Real.log_le_log
      · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      · exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

open Finset

lemma exact_standardTheta {n d : ℕ} (hn : 4 ≤ n) (he : Even n) (hd : 2 ≤ d) :
    (∑ p ∈ (Finset.Icc 1 (n-2)).filter (fun p => Nat.Prime p ∧ d ∣ n-p), Real.log p) =
      (∑ p ∈ (Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.ModEq d p n), Real.log p) := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpn⟩, hp, hdiv⟩
    exact ⟨by omega, hp, (Nat.modEq_iff_dvd' (by omega : p ≤ n)).2 hdiv⟩
  · rintro ⟨hpn, hp, hm⟩
    have hpne : p ≠ n := by
      rintro rfl
      have ht := (Nat.dvd_prime hp).mp (even_iff_two_dvd.mp he)
      omega
    have hdiv := (Nat.modEq_iff_dvd' (by omega : p ≤ n)).1 hm
    have hdiff : 1 < n - p := by
      have hh := Nat.le_of_dvd (by omega : 0 < n - p) hdiv
      omega
    exact ⟨⟨hp.one_le, by omega⟩, hp, hdiv⟩

lemma odd_log_sum_jensen (D : ℕ) (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D ∧ Odd d) :
    ∑ d ∈ s, Real.log (d : ℝ) ≤ (((D + 1) / 2 : ℕ) : ℝ) * Real.log (((D + 1) / 2 : ℕ) : ℝ) := by
  let K := (D + 1) / 2
  change _ ≤ (K : ℝ) * Real.log K
  have hnat (k : ℕ) : ∑ i ∈ range k, (2 * (i : ℝ) + 1) = (k : ℝ)^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  calc
    _ ≤ ∑ i ∈ range K, Real.log (2 * (i : ℝ) + 1) := by
      let f (i : ℕ) := Real.log (2*(i : ℝ)+1)
      let u := s.image (fun d => d/2)
      have hsub : u ⊆ range K := by
        intro i hi
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
        obtain ⟨_,_,⟨j,hj⟩⟩ := hs d hd
        have hdD := (hs d hd).2.1
        apply mem_range.mpr
        dsimp [K]
        omega
      calc
        _ = ∑ i ∈ u, f i := by
          rw [Finset.sum_image]
          · apply sum_congr rfl
            intro d hd
            obtain ⟨_,_,⟨i,hi⟩⟩ := hs d hd
            have hh : 2 * (d / 2) + 1 = d := by omega
            have hhr : 2 * ((d / 2 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hh
            simp [f,hhr]
          · intro a ha b hb h
            obtain ⟨_,_,⟨i,hi⟩⟩ := hs a ha
            obtain ⟨_,_,⟨j,hj⟩⟩ := hs b hb
            dsimp at h
            omega
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro i hi hn
          apply Real.log_nonneg
          linarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ _ := by
      by_cases hK : K=0
      · simp [hK]
      have hk : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
      have h (i : ℕ) : Real.log (2*(i : ℝ)+1) ≤ Real.log K + (2*i+1)/K - 1 := by
        have t := Real.log_le_sub_one_of_pos (show 0 < (2*(i:ℝ)+1)/K by positivity)
        rw [Real.log_div (by positivity) hk.ne'] at t
        linarith
      calc
        _ ≤ ∑ i ∈ range K, (Real.log K + (2*(i:ℝ)+1)/K - 1) := sum_le_sum (fun i _ => h i)
        _ = _ := by
          rw [sum_sub_distrib, sum_add_distrib, ← sum_div, hnat]
          simp [sq, hk.ne']

lemma goldbach_jensen_budget_million {n : ℕ} (hn : 1000000 < n) :
    ((((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1) / 2 : ℕ) : ℝ) *
     Real.log (((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1) / 2 : ℕ) : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ) / 125 := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  change ((((D + 1) / 2 : ℕ) : ℝ) * Real.log (((D + 1) / 2 : ℕ) : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ) / 125
  have hn' : (1000000 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnum : 31 ≤ Nat.sqrt (Nat.sqrt n) := by
    rw [Nat.le_sqrt, Nat.le_sqrt]
    omega
  have hDsq : D ^ 2 * 31 ≤ n := calc
    _ ≤ (n / Nat.sqrt (Nat.sqrt n)) * Nat.sqrt (Nat.sqrt n) :=
      Nat.mul_le_mul (Nat.sqrt_le' _) hnum
    _ ≤ _ := Nat.div_mul_le_self _ _
  let t := Real.sqrt (Real.sqrt (n : ℝ))
  have ht : 31.5 ≤ t := Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by nlinarith))
  have ht0 : 0 < t := by linarith
  have ht_sq : t ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hn_sq := Real.sq_sqrt hn0.le
  have hDsmall : (D : ℝ) ≤ 0.18 * Real.sqrt n := by
    have h : (D : ℝ) ^ 2 * 31 ≤ n := by exact_mod_cast hDsq
    have hs : (50 / 9 * (D : ℝ)) ^ 2 ≤ n := by nlinarith [sq_nonneg (D : ℝ)]
    linarith [Real.le_sqrt_of_sq_le hs]
  have hcount : (((D + 1) / 2 : ℕ) : ℝ) ≤ 0.091 * Real.sqrt n := by
    have hnat : (D + 1) / 2 * 2 ≤ D + 1 := Nat.div_mul_le_self _ _
    have h : (((D + 1) / 2 : ℕ) : ℝ) * 2 ≤ D + 1 := by exact_mod_cast hnat
    have hroot : 999 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  let K := (D + 1) / 2
  by_cases hD0 : K = 0
  · change (K : ℝ) * Real.log K * Real.log n ≤ _
    simp [hD0]
    positivity
  have hlog16 : Real.log 16 ≤ 2.8 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogt : Real.log t ≤ t / 16 + 1.8 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < t / 16 by positivity)
    rw [Real.log_div ht0.ne' (by norm_num)] at h
    linarith
  have hln : Real.log (n : ℝ) ≤ 0.48 * t := by
    have heq : Real.log t = Real.log (n : ℝ) / 2 / 2 := by
      simp only [t, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn0.le]
    linarith
  have hlog7 : 1.93 ≤ Real.log 7 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8/7)
    rw [Real.log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hDlog : Real.log (K : ℝ) ≤ 0.18 * t := by
    have hle : (K : ℝ) ≤ t ^ 2 / 7 := by rw [ht_sq]; dsimp [K]; linarith [Real.sqrt_nonneg (n : ℝ)]
    have h := Real.log_le_log (show (0 : ℝ) < K by exact_mod_cast Nat.pos_of_ne_zero hD0) hle
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h
    norm_num at h
    linarith
  have hprod := mul_le_mul hcount hDlog (Real.log_natCast_nonneg K) (by positivity)
  calc
    _ ≤ (0.091 * Real.sqrt n * (0.18 * t)) * (0.48 * t) :=
      mul_le_mul hprod hln (Real.log_natCast_nonneg _) (by positivity)
    _ = (0.091 * 0.18 * 0.48) * n := by
      calc
        _ = (0.091 * 0.18 * 0.48) * (Real.sqrt n * t ^ 2) := by ring
        _ = _ := by rw [ht_sq, ← sq, hn_sq]
    _ ≤ _ := by linarith

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 := by
  intro hfinite husual n hn he
  by_cases hf : n ≤ 1000000
  · exact hfinite n hn hf he
  have hbig : 1000000 < n := by omega
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n)
  let w := fun d : ℕ => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let a := fun d : ℕ => (n : ℝ) / (Nat.totient d : ℝ)
  let R := fun d : ℕ => (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x), Real.log (x : ℝ))
  let F := fun d : ℕ => (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ d ∣ n - x), Real.log (x : ℝ))
  let E := fun d : ℕ => (∑ p ∈ n.primeFactors.filter (fun p => d ∣ n - p), Real.log (p : ℝ))
  have hsplit (d : ℕ) : F d = R d + E d := theta_split (by omega) he d
  have hweight {d : ℕ} (hd : d ∈ S) : 0 ≤ w d := by
    have hmin := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    exact mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hmin))
  let G := fun d : ℕ => ∑ p ∈ (Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.ModEq d p n), Real.log p
  have hfull : (∑ d ∈ S, w d * |F d - a d|) = ∑ d ∈ S, w d * |G d - a d| := by
    apply Finset.sum_congr rfl
    intro d hd
    have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    by_cases h : d = 1
    · simp [h, w]
    · rw [show F d = G d from exact_standardTheta (by omega) he (by omega)]
  have hs (d : ℕ) (hd : d ∈ S) : 0 < d ∧ d ≤ D ∧ Odd d := by
    obtain ⟨hI,hc⟩ := Finset.mem_filter.mp hd
    obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp hI
    exact ⟨hpos, hle, (hc.of_dvd_right (even_iff_two_dvd.mp he)).odd_of_right⟩
  have hsum : (∑ d ∈ S, w d) ≤ (((D + 1) / 2 : ℕ) : ℝ) * Real.log (((D + 1) / 2 : ℕ) : ℝ) := by
    apply le_trans _ (odd_log_sum_jensen D S hs)
    apply Finset.sum_le_sum
    intro d _
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    simpa [w] using mul_le_mul_of_nonneg_right hmu (Real.log_natCast_nonneg d)
  change (∑ d ∈ S, w d * |R d - a d|) ≤ _
  calc
    _ ≤ ∑ d ∈ S, w d * (|F d - a d| + Real.log n) := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (hweight hd)
      have hc : 0 ≤ E d := by
        apply Finset.sum_nonneg
        intro p hp
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)
      calc
        |R d - a d| = |(F d - a d) - E d| := by rw [hsplit d]; ring_nf
        _ ≤ |F d - a d| + |E d| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg hc]; exact add_le_add_right (correction_le_log (by omega : 0 < n) d) _
    _ = (∑ d ∈ S, w d * |F d - a d|) + (∑ d ∈ S, w d) * Real.log n := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (24 : ℝ) / 125 * n + n / 125 := by
      rw [hfull]
      exact add_le_add (husual n hbig he)
        ((mul_le_mul_of_nonneg_right hsum (Real.log_natCast_nonneg n)).trans (goldbach_jensen_budget_million hbig))
    _ = _ := by ring

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
