import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Good-Reduction Split-Prime Cancellation Reduction

Combining Richmond's rational parametrization with Dirichlet's theorem on primes in arithmetic
progressions (`Nat.forall_exists_prime_gt_and_zmodEq`), we prove unconditionally that for every
nonzero integer `m` and every threshold `B : ℕ`, there exists a positive denominator `D` such that
`27 m D³` is a sum of three integer cubes and **every** prime factor `p ∣ D` satisfies:
  * `B < p`,
  * `p % 3 = 1` (split in `ℤ[ω]`),
  * `¬ ((p : ℤ) ∣ m)` (good reduction).

Peeling off one full prime power `p^e ‖ D` at a time reduces the original conjecture
`SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9` to just two hypotheses:
  1. `H1_asymptotic_split`: asymptotic good-reduction split-prime-power cancellation at `27 m`
     (strictly weaker than `R2.H1`, which requires all split primes including `p = 7` and bad
     primes `p ∣ m`, while avoiding inert primes `p ≡ 2 (mod 3)` unlike `R3`);
  2. `H2_ramified_three`: ramified 3-cancellation `27 n → n` for admissible `n`.
-/

namespace ThreeCubesResearch.AsymptoticSplitCancellationReduction

open SumOfThreeCubes

/-- Asymptotic good-reduction split-prime-power cancellation at multiples of 27. -/
def H1_asymptotic_split : Prop :=
  ∃ B : ℕ, ∀ (p e : ℕ) (m : ℤ),
    p.Prime → B < p → p % 3 = 1 → ¬((p : ℤ) ∣ m) →
    IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * (27 * m)) →
    IsSumOfThreeCubes (27 * m)

/-- Ramified 3-cancellation `27 n → n` for admissible integers `n`. -/
def H2_ramified_three : Prop :=
  ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
    IsSumOfThreeCubes (27 * n) → IsSumOfThreeCubes n

/-- Richmond's identity specialized to `9 k = 27 m` (`k = 3 m`). -/
theorem richmond_identity_27 (m s : ℤ) :
    IsSumOfThreeCubes ((s ^ 2 * (s ^ 6 - 3 * m * s ^ 3 + (3 * m) ^ 2)) ^ 3 * (27 * m)) := by
  let k := 3 * m
  let H := s ^ 6 - k * s ^ 3 + k ^ 2
  refine ⟨(s ^ 3 + k) * H, 3 * k * s ^ 6 - s ^ 9 - k ^ 3, 3 * k * s ^ 3 * (s ^ 3 - k), ?_⟩
  dsimp only [H, k]
  ring

private theorem mod_two_norm : ∀ x : ZMod 2, 1 - x + x ^ 2 ≠ 0 := by decide

private theorem opposite_norm {k : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (1 - (k : ZMod p) + (k : ZMod p) ^ 2) = 0) :
    (1 + (k : ZMod p) + (k : ZMod p) ^ 2) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro e
  have he : 2 * (k : ZMod p) = 0 := by linear_combination e - h
  rcases mul_eq_zero.mp he with h2 | hk
  · have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2
    have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
    subst p
    exact mod_two_norm _ h
  · simp [hk] at h

/-- If `a = 2 * (1 - 3m + 9m²)^(K!) - 1`, then for every prime `p ≤ K`, `p` divides neither `a`
nor `a⁶ - 3m a³ + 9m²`. -/
private theorem avoids_small_primes (m : ℤ) (K p : ℕ) (hp : p.Prime) (hle : p ≤ K) :
    let k : ℤ := 3 * m
    let a : ℤ := 2 * (1 - k + k ^ 2) ^ (K.factorial) - 1
    (a : ZMod p) ≠ 0 ∧ ((a ^ 6 - k * a ^ 3 + k ^ 2 : ℤ) : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hdiv : p - 1 ∣ K.factorial := Nat.dvd_factorial (by omega) (by omega)
  dsimp only
  by_cases h : (1 - ((3 * m : ℤ) : ZMod p) + ((3 * m : ℤ) : ZMod p) ^ 2) = 0
  · have ha : ((2 * (1 - 3 * m + (3 * m) ^ 2) ^ K.factorial - 1 : ℤ) : ZMod p) = -1 := by
      push_cast
      rw [show (1 - 3 * (m : ZMod p) + (3 * (m : ZMod p)) ^ 2) = 0 by simpa using h,
        zero_pow (Nat.factorial_ne_zero K)]
      ring
    refine ⟨?_, ?_⟩
    · rw [ha]
      exact neg_ne_zero.mpr one_ne_zero
    · push_cast
      rw [show (2 * (1 - 3 * (m : ZMod p) + (3 * (m : ZMod p)) ^ 2) ^ K.factorial - 1 : ZMod p) = -1 by
        simpa using ha]
      have hopp := opposite_norm (k := 3 * m) hp h
      intro hzero
      apply hopp
      push_cast at hzero ⊢
      linear_combination hzero
  · have hpow : (1 - ((3 * m : ℤ) : ZMod p) + ((3 * m : ℤ) : ZMod p) ^ 2) ^ K.factorial = 1 := by
      obtain ⟨c, hc⟩ := hdiv
      rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow]
    have ha : ((2 * (1 - 3 * m + (3 * m) ^ 2) ^ K.factorial - 1 : ℤ) : ZMod p) = 1 := by
      push_cast
      rw [show (1 - 3 * (m : ZMod p) + (3 * (m : ZMod p)) ^ 2) ^ K.factorial = 1 by simpa using hpow]
      ring
    refine ⟨?_, ?_⟩
    · rw [ha]
      exact one_ne_zero
    · push_cast
      rw [show (2 * (1 - 3 * (m : ZMod p) + (3 * (m : ZMod p)) ^ 2) ^ K.factorial - 1 : ZMod p) = 1 by
        simpa using ha]
      simpa using h

/-- If a prime `p ≥ 5` divides `s⁶ - k s³ + k²` and does not divide `k`, then `p % 3 = 1`. -/
private theorem split_prime_of_dvd_cyclotomic {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {s k : ℤ} (hpk : ¬((p : ℤ) ∣ k)) (hdiv : (p : ℤ) ∣ s ^ 6 - k * s ^ 3 + k ^ 2) :
    p % 3 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h0 : ((s ^ 6 - k * s ^ 3 + k ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  have hk0 : (k : ZMod p) ≠ 0 := fun hk => hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk)
  let r : ZMod p := -(s : ZMod p) ^ 3 / (k : ZMod p)
  have hr_poly : r ^ 2 + r + 1 = 0 := by
    dsimp only [r]
    field_simp [hk0]
    push_cast at h0
    linear_combination h0
  have hr3 : r ^ 3 = 1 := by
    linear_combination (r - 1) * hr_poly
  have hr_ne1 : r ≠ 1 := by
    intro h1
    rw [h1] at hr_poly
    have h3 : (3 : ZMod p) = 0 := by linear_combination hr_poly
    have hd3 : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).1 h3
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd3
    omega
  have hr_ne0 : r ≠ 0 := by
    intro h0'
    rw [h0'] at hr_poly
    norm_num at hr_poly
  let u : (ZMod p)ˣ := Units.mk0 r hr_ne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hr3
  have hu_ne1 : u ≠ 1 := by
    intro h1
    apply hr_ne1
    simpa [u] using congrArg Units.val h1
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hne1 : orderOf u ≠ 1 := fun h1 => hu_ne1 (orderOf_eq_one_iff.mp h1)
    exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hcard_dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hcard_dvd
  omega

/-- **Unconditional Dirichlet-on-Richmond Theorem**:
For every nonzero integer `m` and every threshold `B : ℕ`, there exists a positive denominator `D`
such that `27 m D³` is a sum of three integer cubes and every prime factor `p ∣ D` satisfies
`B < p`, `p % 3 = 1`, and `¬ ((p : ℤ) ∣ m)`. -/
theorem exists_split_good_denominator (m : ℤ) (hm : m ≠ 0) (B : ℕ) :
    ∃ D : ℕ, 0 < D ∧
      IsSumOfThreeCubes ((D : ℤ) ^ 3 * (27 * m)) ∧
      ∀ p : ℕ, p.Prime → p ∣ D → B < p ∧ p % 3 = 1 ∧ ¬((p : ℤ) ∣ m) := by
  let K : ℕ := B + 4
  let M : ℕ := K.factorial
  have hM : M ≠ 0 := Nat.factorial_ne_zero K
  let k : ℤ := 3 * m
  let a : ℤ := 2 * (1 - k + k ^ 2) ^ M - 1
  -- Show IsCoprime a M: no prime dividing M divides a.
  have hcop : IsCoprime a (M : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (dvd_trans hdvd (Nat.gcd_dvd_left _ _))
    have hpM : p ∣ M := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have hle : p ≤ K := hp.dvd_factorial.mp hpM
    have hna := (avoids_small_primes m K p hp hle).1
    exact hna ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hpa)
  -- Apply Dirichlet's theorem in Mathlib!
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max K m.natAbs) hM hcop
  have hqK : K < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hqm : m.natAbs < q := lt_of_le_of_lt (le_max_right _ _) hq_gt
  have hqB : B < q := by omega
  have hq5 : 5 ≤ q := by omega
  have hq_ndvd_m : ¬((q : ℤ) ∣ m) := by
    intro hd
    have hnat : q ∣ m.natAbs := Int.natCast_dvd.mp hd
    have hle : q ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hnat
    omega
  -- q ≡ 1 (mod 3) since 3 ∣ K! = M and a ≡ 1 (mod 3).
  have hq_mod3 : q % 3 = 1 := by
    have h3M : (3 : ℤ) ∣ (M : ℤ) := by
      exact_mod_cast Nat.dvd_factorial (by decide : 0 < 3) (by omega : 3 ≤ K)
    have hqa3 : (q : ℤ) ≡ a [ZMOD 3] := hq_mod.of_dvd h3M
    have hbase : 1 - k + k ^ 2 ≡ 1 [ZMOD 3] := by
      refine Int.modEq_iff_dvd.mpr ⟨m - 3 * m ^ 2, ?_⟩
      dsimp only [k]; ring
    have ha3 : a ≡ 1 [ZMOD 3] := by
      have hpow := hbase.pow M
      simp only [one_pow] at hpow
      have h2 := hpow.mul_left 2
      have hsub := h2.sub_right 1
      simpa [a] using hsub
    have hq1 : (q : ℤ) ≡ 1 [ZMOD 3] := hqa3.trans ha3
    rw [Int.ModEq] at hq1
    omega
  -- Define H = q⁶ - 3m q³ + 9m² > 0 and D = q² * H.toNat.
  let H : ℤ := (q : ℤ) ^ 6 - k * (q : ℤ) ^ 3 + k ^ 2
  have hH_pos : 0 < H := by
    have h4H : 4 * H = (2 * (q : ℤ) ^ 3 - k) ^ 2 + 3 * k ^ 2 := by dsimp only [H]; ring
    have hk_ne : k ≠ 0 := mul_ne_zero (by decide) hm
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk_ne
    nlinarith [sq_nonneg (2 * (q : ℤ) ^ 3 - k)]
  let D : ℕ := q ^ 2 * H.toNat
  have hH_cast : (H.toNat : ℤ) = H := Int.toNat_of_nonneg hH_pos.le
  have hD_cast : (D : ℤ) = (q : ℤ) ^ 2 * H := by
    dsimp only [D]
    push_cast
    rw [hH_cast]
  have hD_pos : 0 < D := Nat.mul_pos (pow_pos hq_prime.pos 2) (by omega)
  refine ⟨D, hD_pos, ?_, ?_⟩
  · rw [hD_cast]
    exact richmond_identity_27 m q
  · intro p hp hpD
    rcases hp.dvd_mul.mp hpD with hpq2 | hpH
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpq2)
      subst hpq
      exact ⟨hqB, hq_mod3, hq_ndvd_m⟩
    · have hpH_int : (p : ℤ) ∣ H := by
        rw [← hH_cast]
        exact Int.natCast_dvd_natCast.mpr hpH
      have hp_gt_K : K < p := by
        by_contra hle
        push Not at hle
        have hpM : (p : ℤ) ∣ (M : ℤ) := by
          exact_mod_cast Nat.dvd_factorial hp.pos hle
        have hqp : (q : ℤ) ≡ a [ZMOD p] := hq_mod.of_dvd hpM
        have hHp : H ≡ a ^ 6 - k * a ^ 3 + k ^ 2 [ZMOD p] := by
          dsimp only [H]
          exact ((hqp.pow 6).sub ((hqp.pow 3).mul_left k)).add_right (k ^ 2)
        have hzero : (H : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd H p).mpr hpH_int
        have hEq : (H : ZMod p) = ((a ^ 6 - k * a ^ 3 + k ^ 2 : ℤ) : ZMod p) :=
          (ZMod.intCast_eq_intCast_iff _ _ p).mpr hHp
        rw [hEq] at hzero
        exact (avoids_small_primes m K p hp hle).2 hzero
      have hpB : B < p := by omega
      have hp5 : 5 ≤ p := by omega
      have hp_ndvd_m : ¬((p : ℤ) ∣ m) := by
        intro hpm
        have hpk : (p : ℤ) ∣ k := dvd_mul_of_dvd_right hpm 3
        have hpq6 : (p : ℤ) ∣ (q : ℤ) ^ 6 := by
          have hsub : (q : ℤ) ^ 6 = H + k * (q : ℤ) ^ 3 - k ^ 2 := by dsimp only [H]; ring
          rw [hsub]
          exact dvd_sub (dvd_add hpH_int (dvd_mul_of_dvd_left hpk _)) (dvd_pow hpk (by decide : 2 ≠ 0))
        have hpq : p ∣ q := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hpq6))
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
        subst heq
        exact hq_ndvd_m hpm
      have hp_ndvd_k : ¬((p : ℤ) ∣ k) := by
        intro hpk
        have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        rcases hp_int.dvd_or_dvd hpk with h3 | hm'
        · have : p ∣ 3 := Int.natCast_dvd_natCast.mp h3
          have : p ≤ 3 := Nat.le_of_dvd (by decide) this
          omega
        · exact hp_ndvd_m hm'
      exact ⟨hpB, split_prime_of_dvd_cyclotomic hp hp5 hp_ndvd_k hpH_int, hp_ndvd_m⟩

/-- Strong-induction peeling of split good-reduction prime powers from `D³ * (27 m)`. -/
private theorem peel_split_good_denominator {B : ℕ}
    (h1 : ∀ (p e : ℕ) (m : ℤ),
      p.Prime → B < p → p % 3 = 1 → ¬((p : ℤ) ∣ m) →
      IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * (27 * m)) → IsSumOfThreeCubes (27 * m)) :
    ∀ (D : ℕ), 0 < D → ∀ (m : ℤ),
      (∀ p : ℕ, p.Prime → p ∣ D → B < p ∧ p % 3 = 1 ∧ ¬((p : ℤ) ∣ m)) →
      IsSumOfThreeCubes ((D : ℤ) ^ 3 * (27 * m)) →
      IsSumOfThreeCubes (27 * m) := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD m hfac hrep
    by_cases hD1 : D = 1
    · subst hD1
      simpa using hrep
    · obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hD1
      let e := D.factorization p
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hD.ne' hpD
      have hpe_dvd : p ^ e ∣ D := Nat.ordProj_dvd D p
      obtain ⟨D', hDD'⟩ := hpe_dvd
      have hD'_pos : 0 < D' := by
        by_contra h0
        have : D' = 0 := by omega
        rw [this, mul_zero] at hDD'
        omega
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
      have hD'_lt : D' < D := by
        calc D' = 1 * D' := (one_mul D').symm
          _ < p ^ e * D' := Nat.mul_lt_mul_of_pos_right hpe_gt1 hD'_pos
          _ = D := hDD'.symm
      have hp_ndvd_D' : ¬(p ∣ D') := by
        intro hdiv'
        have hpe1 : p ^ (e + 1) ∣ D := by
          rw [hDD', pow_succ]
          exact mul_dvd_mul_left (p ^ e) hdiv'
        have hle := (hp.pow_dvd_iff_le_factorization hD.ne').mp hpe1
        omega
      obtain ⟨hpB, hp3, hpm⟩ := hfac p hp hpD
      have hp_ndvd_m' : ¬((p : ℤ) ∣ (D' : ℤ) ^ 3 * m) := by
        intro hd
        have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        rcases hp_int.dvd_or_dvd hd with hD'3 | hm'
        · have : (p : ℤ) ∣ (D' : ℤ) := hp_int.dvd_of_dvd_pow hD'3
          exact hp_ndvd_D' (Int.natCast_dvd_natCast.mp this)
        · exact hpm hm'
      have hrep' : IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * (27 * ((D' : ℤ) ^ 3 * m))) := by
        have heq : (p : ℤ) ^ (3 * e) * (27 * ((D' : ℤ) ^ 3 * m)) = (D : ℤ) ^ 3 * (27 * m) := by
          rw [hDD']
          push_cast
          ring
        rw [heq]
        exact hrep
      have hstep : IsSumOfThreeCubes (27 * ((D' : ℤ) ^ 3 * m)) :=
        h1 p e ((D' : ℤ) ^ 3 * m) hp hpB hp3 hp_ndvd_m' hrep'
      have hstep' : IsSumOfThreeCubes ((D' : ℤ) ^ 3 * (27 * m)) := by
        simpa [mul_left_comm, mul_comm, mul_assoc] using hstep
      have hfac' : ∀ q : ℕ, q.Prime → q ∣ D' → B < q ∧ q % 3 = 1 ∧ ¬((q : ℤ) ∣ m) :=
        fun q hq hqD' => hfac q hq (by rw [hDD']; exact dvd_mul_of_dvd_right hqD' _)
      exact ih D' hD'_lt hD'_pos m hfac' hstep'

/-- **Main Reduction Theorem**:
Asymptotic good-reduction split-prime-power cancellation (`H1_asymptotic_split`) together with
ramified 3-cancellation (`H2_ramified_three`) implies the full conjecture
`SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9`. -/
theorem reduction_of_asymptotic_split_and_three
    (h1 : H1_asymptotic_split) (h2 : H2_ramified_three) :
    ∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  obtain ⟨B, hB⟩ := h1
  intro n
  refine ⟨mod_9_of_isSumOfThreeCubes n, fun hadm => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, 0, 0, by norm_num⟩
  · apply h2 n hadm
    obtain ⟨D, hD_pos, hD_rep, hD_fac⟩ := exists_split_good_denominator n hn0 B
    exact peel_split_good_denominator hB D hD_pos n hD_fac hD_rep

end ThreeCubesResearch.AsymptoticSplitCancellationReduction
