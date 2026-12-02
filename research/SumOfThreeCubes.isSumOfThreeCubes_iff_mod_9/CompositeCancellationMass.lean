import GeneralCancellationPowers
import InertPrimeCancellation
import BadReductionCancellation

/-! Unified sharp local cancellation bounds across all primes (3, split primes
p ≡ 1 mod 3, and inert primes p ≡ 2 mod 3 including p = 2) and their Chinese
remainder theorem combination for arbitrary composite denominators D > 0. -/
namespace ThreeCubesResearch.CompositeCancellationMass
open CancellationCounts SmoothPrimeCancellation

private theorem finEquiv_eq_cast (q : ℕ) [NeZero q] (a : Fin q) :
    ZMod.finEquiv q a = (a.val : ZMod q) := by
  cases q with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ q => exact (Fin.natCast_eq_mk a.isLt).symm

theorem count_eq_zmod (q : ℕ) [NeZero q] (n : ℤ) :
    count q n = ∑ x : Fin 3 → ZMod q, if (∑ i : Fin 3, x i ^ 3) = (n : ZMod q) then 1 else 0 := by
  let E : V q ≃ (Fin 3 → ZMod q) := Equiv.piCongrRight (fun _ => (ZMod.finEquiv q).toEquiv)
  unfold count
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  have hiff : sumCubes (fun i => ((x i).val : ℤ)) ≡ n [ZMOD (q : ℤ)] ↔
      (∑ i : Fin 3, (E x i) ^ 3) = (n : ZMod q) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [sumCubes, E, finEquiv_eq_cast]
  simp only [hiff]

theorem count_zero_mod (n : ℤ) : count 0 n = 0 := by
  unfold count
  have : IsEmpty (V 0) := ⟨fun f => (f 0).elim0⟩
  simp

/-- Multiplicativity of ternary cube-congruence counts for coprime moduli. -/
theorem count_mul_coprime {q₁ q₂ : ℕ} (hcop : q₁.Coprime q₂) (n : ℤ) :
    count (q₁ * q₂) n = count q₁ n * count q₂ n := by
  by_cases h1 : q₁ = 0
  · subst h1; simp [count_zero_mod]
  by_cases h2 : q₂ = 0
  · subst h2; simp [count_zero_mod]
  have : NeZero q₁ := ⟨h1⟩
  have : NeZero q₂ := ⟨h2⟩
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero h1 h2⟩
  rw [count_eq_zmod (q₁ * q₂), count_eq_zmod q₁, count_eq_zmod q₂]
  let cr := ZMod.chineseRemainder hcop
  let E : (Fin 3 → ZMod (q₁ * q₂)) ≃ (Fin 3 → ZMod q₁) × (Fin 3 → ZMod q₂) :=
    (Equiv.piCongrRight (fun _ => cr.toEquiv)).trans
      (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod q₁) (fun _ => ZMod q₂))
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have hiff (a : Fin 3 → ZMod q₁) (b : Fin 3 → ZMod q₂) :
      (∑ i : Fin 3, (E.symm (a, b) i) ^ 3) = (n : ZMod (q₁ * q₂)) ↔
      (∑ i : Fin 3, a i ^ 3) = (n : ZMod q₁) ∧ (∑ i : Fin 3, b i ^ 3) = (n : ZMod q₂) := by
    constructor
    · intro h
      have hm := congrArg cr h
      simp only [map_sum, map_pow, map_intCast] at hm
      have hcoord (i : Fin 3) : cr (E.symm (a, b) i) = (a i, b i) := by
        change cr (cr.symm (a i, b i)) = (a i, b i)
        exact cr.apply_symm_apply _
      simp_rw [hcoord] at hm
      exact ⟨by simpa [Prod.fst_sum] using congrArg Prod.fst hm,
        by simpa [Prod.snd_sum] using congrArg Prod.snd hm⟩
    · rintro ⟨ha, hb⟩
      apply cr.injective
      simp only [map_sum, map_pow, map_intCast]
      have hcoord (i : Fin 3) : cr (E.symm (a, b) i) = (a i, b i) := by
        change cr (cr.symm (a i, b i)) = (a i, b i)
        exact cr.apply_symm_apply _
      simp_rw [hcoord]
      ext
      · simpa [Prod.fst_sum] using ha
      · simpa [Prod.snd_sum] using hb
  simp_rw [hiff]
  have split_ite (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P ∧ Q then (1 : ℕ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  simp_rw [split_ite]
  rw [← Finset.sum_mul_sum]

/-- Scaling the target by the cube of a unit modulo q leaves count q unchanged. -/
theorem count_unit_scale {d q : ℕ} (hcop : d.Coprime q) (n : ℤ) :
    count q ((d : ℤ) ^ 3 * n) = count q n := by
  by_cases hq : q = 0
  · subst hq; simp [count_zero_mod]
  have : NeZero q := ⟨hq⟩
  rw [count_eq_zmod q, count_eq_zmod q]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d q).mpr hcop
  let E : (Fin 3 → ZMod q) ≃ (Fin 3 → ZMod q) :=
    Equiv.piCongrRight (fun _ => Units.mulLeft u)
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  have hsum : (∑ i : Fin 3, (E x i) ^ 3) = (u : ZMod q) ^ 3 * ∑ i : Fin 3, x i ^ 3 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((u : ZMod q) * x i) ^ 3 = (u : ZMod q) ^ 3 * x i ^ 3
    exact mul_pow _ _ 3
  have hcast : (((d : ℤ) ^ 3 * n : ℤ) : ZMod q) = (u : ZMod q) ^ 3 * (n : ZMod q) := by
    push_cast
    rw [hu]
  rw [hsum, hcast]
  have hiff : (u : ZMod q) ^ 3 * (∑ i : Fin 3, x i ^ 3) = (u : ZMod q) ^ 3 * (n : ZMod q) ↔
      (∑ i : Fin 3, x i ^ 3) = (n : ZMod q) :=
    ⟨((u ^ 3).isUnit).mul_left_cancel, fun h => by rw [h]⟩
  simp only [hiff]

def baseExp (p : ℕ) : ℕ := if p = 3 then 2 else 1

def primeMultiplier (p e : ℕ) : ℕ :=
  if p = 3 then 6 * e + 1 else if p % 3 = 1 then 2 * e + 1 else e + 1

def compositeMultiplier (D : ℕ) : ℕ :=
  ∏ p ∈ D.primeFactors, primeMultiplier p (D.factorization p)

/-- Unified sharp prime-power bound across all primes: 3, split primes p ≡ 1 mod 3,
and inert primes p ≡ 2 mod 3 (including p = 2). -/
theorem prime_power_bound {p : ℕ} (hp : p.Prime) (e k : ℕ) (n : ℤ)
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    count (p ^ (3 * e) * p ^ (k + baseExp p)) ((p : ℤ) ^ (3 * e) * n) ≤
      primeMultiplier p e * ((p ^ e) ^ 6 * count (p ^ (k + baseExp p)) n) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h3 : p = 3
  · subst h3
    simp only [baseExp, primeMultiplier, ↓reduceIte]
    have h := GeneralCancellationPowers.three e k n hn
    rw [power_divisible_row] at h
    have h1 : 3 ^ ((k + 2) + 3 * e) = 3 ^ (3 * e) * 3 ^ (k + 2) := by
      rw [add_comm, pow_add]
    have h2 : (27 : ℤ) ^ e = (3 : ℤ) ^ (3 * e) := by
      rw [show (27 : ℤ) = (3 : ℤ) ^ 3 by norm_num, ← pow_mul]
    rw [h1, h2] at h
    exact h
  · simp only [baseExp, primeMultiplier, h3, ↓reduceIte]
    by_cases h1 : p % 3 = 1
    · simp only [h1, ↓reduceIte]
      have h := GeneralCancellationPowers.split h1 e k n
      rw [power_divisible_row] at h
      exact h
    · simp only [h1, ↓reduceIte]
      have h2 : p % 3 = 2 := by
        have hnd : ¬3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
        omega
      have h := InertPrimeCancellation.power_bound h2 e k n
      rw [power_divisible_row] at h
      exact h

private theorem compositeMultiplier_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) :
    compositeMultiplier (a * b) = compositeMultiplier a * compositeMultiplier b := by
  unfold compositeMultiplier
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hzero : b.factorization p = 0 := by
      rw [Nat.mem_primeFactors] at hnot
      by_contra hnz
      exact hnot ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_factorization_pos hnz, hb⟩
    rw [hzero, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hzero : a.factorization p = 0 := by
      rw [Nat.mem_primeFactors] at hnot
      by_contra hnz
      exact hnot ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_factorization_pos hnz, ha⟩
    rw [hzero, zero_add]

private theorem compositeMultiplier_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    compositeMultiplier (p ^ e) = primeMultiplier p e := by
  unfold compositeMultiplier
  rw [Nat.primeFactors_pow p he.ne', hp.primeFactors, Finset.prod_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

theorem composite_count_bound (D : ℕ) (hD : D ≠ 0) (q : ℕ)
    (hq : ∀ p ∈ D.primeFactors, p ^ baseExp p ∣ q) (n : ℤ)
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    count (D ^ 3 * q) ((D : ℤ) ^ 3 * n) ≤
      compositeMultiplier D * (D ^ 6 * count q n) := by
  induction D using Nat.strong_induction_on generalizing q with
  | h D ih =>
    by_cases h1 : D = 1
    · subst h1
      simp [compositeMultiplier]
    by_cases hq0 : q = 0
    · subst hq0
      simp [count_zero_mod]
    let p := D.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpD : p ∣ D := Nat.minFac_dvd D
    obtain ⟨e, D', hndD', hD_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD p hp.ne_one
    have he_pos : 0 < e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero, one_mul] at hD_eq
      exact hndD' (hD_eq ▸ hpD)
    have hD'_ne : D' ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hD_eq; exact hD hD_eq
    have hD'_lt : D' < D := by
      rw [hD_eq]
      have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hD'_ne) hpe
    have hcop_D : (p ^ e).Coprime D' := (hp.coprime_iff_not_dvd.mpr hndD').pow_left e
    obtain ⟨r, q', hndq', hq_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 p hp.ne_one
    have hcop_q : (p ^ r).Coprime q' := (hp.coprime_iff_not_dvd.mpr hndq').pow_left r
    have hq'_ne : q' ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hq_eq; exact hq0 hq_eq
    have hp_mem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hD⟩
    have hbase_le : baseExp p ≤ r := by
      have hdvd : p ^ baseExp p ∣ p ^ r * q' := hq_eq ▸ hq p hp_mem
      have hdvd' : p ^ baseExp p ∣ p ^ r :=
        ((hp.coprime_iff_not_dvd.mpr hndq').pow_left (baseExp p)).dvd_of_dvd_mul_right hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd'
    obtain ⟨k, hr_eq⟩ : ∃ k, r = k + baseExp p := ⟨r - baseExp p, (Nat.sub_add_cancel hbase_le).symm⟩
    have hq'_cond : ∀ l ∈ D'.primeFactors, l ^ baseExp l ∣ q' := by
      intro l hl
      have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl
      have hl_dvd_D' : l ∣ D' := Nat.dvd_of_mem_primeFactors hl
      have hl_ne_p : l ≠ p := fun h => hndD' (h ▸ hl_dvd_D')
      have hl_mem : l ∈ D.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hl_prime, hD_eq ▸ dvd_mul_of_dvd_right hl_dvd_D' _, hD⟩
      have hdvd : l ^ baseExp l ∣ p ^ r * q' := hq_eq ▸ hq l hl_mem
      have hcop_lp : (l ^ baseExp l).Coprime (p ^ r) :=
        ((hl_prime.coprime_iff_not_dvd.mpr fun h =>
          hl_ne_p ((Nat.prime_dvd_prime_iff_eq hl_prime hp).mp h)).pow_left _).pow_right _
      exact hcop_lp.dvd_of_dvd_mul_left hdvd
    have hIH := ih D' hD'_lt hD'_ne q' hq'_cond
    have hP := prime_power_bound hp e k n hn
    have hcop_all : (p ^ (3 * e) * p ^ r).Coprime (D' ^ 3 * q') := by
      have hc1 : (p ^ (3 * e)).Coprime (D' ^ 3) := ((hp.coprime_iff_not_dvd.mpr hndD').pow_left _).pow_right _
      have hc2 : (p ^ (3 * e)).Coprime q' := (hp.coprime_iff_not_dvd.mpr hndq').pow_left _
      have hc3 : (p ^ r).Coprime (D' ^ 3) := ((hp.coprime_iff_not_dvd.mpr hndD').pow_left _).pow_right _
      exact (hc1.mul_right hc2).mul_left (hc3.mul_right hcop_q)
    have hmod_split : D ^ 3 * q = (p ^ (3 * e) * p ^ r) * (D' ^ 3 * q') := by
      rw [hD_eq, hq_eq, mul_pow, ← pow_mul, mul_comm e 3]; ring
    have htgt_split : (D : ℤ) ^ 3 * n = (D' : ℤ) ^ 3 * ((p : ℤ) ^ (3 * e) * n) := by
      rw [hD_eq]; push_cast; rw [mul_pow, ← pow_mul, mul_comm e 3]; ring
    have htgt_split' : (D : ℤ) ^ 3 * n = ((p ^ e : ℕ) : ℤ) ^ 3 * ((D' : ℤ) ^ 3 * n) := by
      rw [hD_eq]; push_cast; ring
    have hfactor : count (D ^ 3 * q) ((D : ℤ) ^ 3 * n) =
        count (p ^ (3 * e) * p ^ r) ((p : ℤ) ^ (3 * e) * n) * count (D' ^ 3 * q') ((D' : ℤ) ^ 3 * n) := by
      rw [hmod_split, count_mul_coprime hcop_all]
      congr 1
      · rw [htgt_split]
        have hc : D'.Coprime (p ^ (3 * e) * p ^ r) :=
          ((hp.coprime_iff_not_dvd.mpr hndD').symm.pow_right _).mul_right
            ((hp.coprime_iff_not_dvd.mpr hndD').symm.pow_right _)
        exact count_unit_scale hc _
      · rw [htgt_split']
        have hc : (p ^ e).Coprime (D' ^ 3 * q') :=
          ((hp.coprime_iff_not_dvd.mpr hndD').pow_left e).pow_right 3 |>.mul_right
            ((hp.coprime_iff_not_dvd.mpr hndq').pow_left e)
        exact count_unit_scale hc _
    have hmult : compositeMultiplier D = primeMultiplier p e * compositeMultiplier D' := by
      rw [hD_eq, compositeMultiplier_mul_coprime (pow_ne_zero e hp.ne_zero) hD'_ne hcop_D,
        compositeMultiplier_prime_pow hp he_pos]
    have hcount_q : count q n = count (p ^ r) n * count q' n := by
      rw [hq_eq, count_mul_coprime hcop_q]
    have hD6 : D ^ 6 = (p ^ e) ^ 6 * D' ^ 6 := by
      rw [hD_eq, mul_pow]
    rw [hfactor, hmult, hD6, hcount_q, hr_eq]
    calc
      count (p ^ (3 * e) * p ^ (k + baseExp p)) ((p : ℤ) ^ (3 * e) * n) *
          count (D' ^ 3 * q') ((D' : ℤ) ^ 3 * n)
        ≤ (primeMultiplier p e * ((p ^ e) ^ 6 * count (p ^ (k + baseExp p)) n)) *
          (compositeMultiplier D' * (D' ^ 6 * count q' n)) := Nat.mul_le_mul hP hIH
      _ = _ := by ring

/-- Global composite-denominator local cancellation bound: for every admissible n,
every positive integer D, and every modulus D³ * q where q is divisible by
p^(baseExp p) for each prime p ∣ D (so at least rad(D), with an extra factor of 3
when 3 ∣ D), the fraction of solutions to x³ + y³ + z³ ≡ D³ n (mod D³ q) with all
three coordinates divisible by D is at least 1 / compositeMultiplier D. -/
theorem composite_cancellation_bound (D : ℕ) [NeZero D] (q : ℕ)
    (hq : ∀ p ∈ D.primeFactors, p ^ baseExp p ∣ q) (n : ℤ)
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    count (D ^ 3 * q) ((D : ℤ) ^ 3 * n) ≤
      compositeMultiplier D * rowCount (0 : V D) (D ^ 2 * q) ((D : ℤ) ^ 3 * n) := by
  rw [power_divisible_row]
  exact composite_count_bound D (NeZero.ne D) q hq n hn

#print axioms count_mul_coprime
#print axioms count_unit_scale
#print axioms prime_power_bound
#print axioms composite_count_bound
#print axioms composite_cancellation_bound
end ThreeCubesResearch.CompositeCancellationMass
