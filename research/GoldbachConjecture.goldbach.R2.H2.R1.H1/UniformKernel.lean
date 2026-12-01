import ConvolutionEuler
import Cutoff

/-! The square-root moment of the positive convolution kernel for an even input.
A finite constant independent of the input controls the total contribution
of the small primes. Larger primes can be paid for by a power of the input. -/
namespace OMA.GoldbachMainTerm
open Finset

noncomputable def halfFactor (p : ℕ) : ℝ := (1 - Real.sqrt p / p.totient)⁻¹

private theorem extra_ge_three {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ extraPrimes 2 n) :
    p.Prime ∧ 3 ≤ p := by
  obtain ⟨hprime,_,hn2⟩ := (extraPrimes_mem hn).mp hp
  refine ⟨hprime,?_⟩
  by_contra! h
  have : p = 2 := by have := hprime.two_le; omega
  subst p
  exact hn2 (dvd_refl 2)

theorem halfFactor_bounds {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    0 < 1 - Real.sqrt p / p.totient ∧ halfFactor p ≤ 8 := by
  rw [halfFactor, Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hsq : Real.sqrt p ≤ (7/8:ℝ)*((p:ℝ)-1) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith
    · nlinarith [sq_nonneg ((p:ℝ)-3)]
  have hr : Real.sqrt p / ((p:ℝ)-1) ≤ 7/8 := (div_le_iff₀ (by linarith)).mpr hsq
  have hd : 0 < 1 - Real.sqrt p / ((p:ℝ)-1) := by linarith
  refine ⟨hd,?_⟩
  rw [inv_eq_one_div,div_le_iff₀ hd]
  linarith

theorem halfFactor_le_two {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : halfFactor p ≤ 2 := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast h7
  rw [halfFactor,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  have hsq : Real.sqrt p ≤ ((p:ℝ)-1)/2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith
    · nlinarith [sq_nonneg ((p:ℝ)-7)]
  have hr : Real.sqrt p / ((p:ℝ)-1) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [inv_eq_one_div, div_le_iff₀ (by linarith : (0:ℝ) < 1-Real.sqrt p / ((p:ℝ)-1))]
  linarith

/-- The fixed power 1/32 is chosen below the saving from the cutoff. -/
theorem uniform_half_moment {n : ℕ} (hn : 0 < n) :
    ∃ M : ℝ, HasSum (fun r : ℕ => extraKernel 2 n r * Real.sqrt r) M ∧
      M ≤ 8^(2^32 : ℕ) * (n:ℝ)^(1/32:ℝ) := by
  let S := extraPrimes 2 n
  let small := S.filter (· < 2^32)
  let large := S \ small
  have hpos (p : ℕ) (hp : p ∈ S) := halfFactor_bounds (extra_ge_three hn.ne' hp).1 (extra_ge_three hn.ne' hp).2
  have hratio (p : ℕ) (hp : p ∈ S) : Real.sqrt p < (p.totient:ℝ) := by
    have hd : (0:ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr (extra_ge_three hn.ne' hp).1.pos
    exact (div_lt_one hd).mp (by linarith [(hpos p hp).1])
  have hs := hasSum_extraKernel_moment (b:=2) hn.ne' (1/2:ℝ)
    (fun p hp => by rw [← Real.sqrt_eq_rpow]; exact hratio p hp)
  simp only [← Real.sqrt_eq_rpow] at hs
  refine ⟨∏ p ∈ S, halfFactor p,hs,?_⟩
  have hsmall : ∏ p ∈ small,halfFactor p ≤ 8^(2^32 : ℕ) := by
    have hc : small ⊆ range (2^32) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    calc
      _ ≤ ∏ _p ∈ small,(8:ℝ) := prod_le_prod (fun p hp => inv_nonneg.mpr (hpos p (mem_filter.mp hp).1).1.le)
        (fun p hp => (hpos p (mem_filter.mp hp).1).2)
      _ = 8^small.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simpa using card_le_card hc)
  have hlarge : ∏ p ∈ large,halfFactor p ≤ (n:ℝ)^(1/32:ℝ) := by
    have ht (p : ℕ) (hp : p ∈ large) : 2^32 ≤ p := by
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      change p ∉ S.filter _ at h2
      by_contra! h
      exact h2 (mem_filter.mpr ⟨h1,h⟩)
    have hsub : large ⊆ n.primeFactors := by
      intro p hp
      exact (mem_filter.mp (mem_sdiff.mp hp).1).1
    have hprod : ∏ p ∈ large,p ≤ n := by
      apply Nat.le_of_dvd hn
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
    calc
      _ ≤ ∏ p ∈ large,(p:ℝ)^(1/32:ℝ) := by
        apply prod_le_prod (fun p hp => inv_nonneg.mpr (hpos p (mem_sdiff.mp hp).1).1.le)
        intro p hp
        have h32 := ht p hp
        apply (halfFactor_le_two (extra_ge_three hn.ne' (mem_sdiff.mp hp).1).1 (by omega)).trans
        have hh : (2:ℝ)^32 ≤ p := by exact_mod_cast h32
        calc
          (2:ℝ) = ((2:ℝ)^32)^(1/32:ℝ) := by
            rw [← Real.rpow_natCast (2:ℝ) (32:ℕ),← Real.rpow_mul (by norm_num)]
            norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) hh (by norm_num)
      _ = (∏ p ∈ large,(p:ℝ))^(1/32:ℝ) :=
        Real.finsetProd_rpow large (fun p => (p:ℝ)) (fun _ _ => by positivity) _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by simpa only [Nat.cast_prod] using (show ((∏ p ∈ large,p : ℕ):ℝ) ≤ n from by exact_mod_cast hprod)) (by norm_num)
  rw [← prod_sdiff (filter_subset _ _ : small ⊆ S), mul_comm]
  exact mul_le_mul hsmall hlarge (prod_nonneg fun p hp => inv_nonneg.mpr (hpos p (mem_sdiff.mp hp).1).1.le) (by positivity)

theorem exists_uniform_half_moment :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
      ∃ M : ℝ, HasSum (fun r : ℕ => extraKernel 2 n r * Real.sqrt r) M ∧
        M ≤ K*(n:ℝ)^(1/32:ℝ) :=
  ⟨8^(2^32:ℕ),pow_nonneg (by norm_num) _,fun _ hn => uniform_half_moment hn⟩

#print axioms uniform_half_moment
end OMA.GoldbachMainTerm
