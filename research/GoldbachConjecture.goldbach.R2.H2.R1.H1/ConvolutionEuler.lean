import ConvolutionMoment
import Mathlib.NumberTheory.EulerProduct.Basic

namespace OMA.GoldbachMainTerm

open Finset ArithmeticFunction

/-- The finite set of primes removed on passing from the base modulus to n. -/
def extraPrimes (b n : ℕ) := n.primeFactors.filter (fun p => ¬ p ∣ b)

theorem extraPrimes_mem {b n p : ℕ} (hn : n ≠ 0) :
    p ∈ extraPrimes b n ↔ p.Prime ∧ p ∣ n ∧ ¬p ∣ b := by
  simp [extraPrimes, Nat.mem_primeFactors, hn, and_assoc]

theorem extraKernel_support {b n : ℕ} (hn : n ≠ 0) :
    Function.support (fun r => extraKernel b n r) ⊆ Nat.factoredNumbers (extraPrimes b n) := by
  intro r hr
  change extraKernel b n r ≠ 0 at hr
  have hr' : r ≠ 0 := by rintro rfl; exact hr ArithmeticFunction.map_zero
  refine Nat.mem_factoredNumbers.mpr ⟨hr', ?_⟩
  intro p hp
  by_contra hnot
  have hpr := Nat.prime_of_mem_primeFactorsList hp
  have hnp : ¬(p ∣ n ∧ ¬p ∣ b) := fun h => hnot ((extraPrimes_mem hn).mpr ⟨hpr,h⟩)
  have hz : extraWeight b n p=0 := by simp [extraWeight, hnp]
  apply hr
  change (if r=0 then 0 else (r.primeFactorsList.map (extraWeight b n)).prod)=0
  rw [if_neg hr']
  exact List.prod_eq_zero (List.mem_map.mpr ⟨p,hp,hz⟩)

/-- All positive local moment ratios are strictly below one under the displayed
finite list of inequalities. The global sum is exactly the finite Euler product. -/
theorem hasSum_extraKernel_moment {b n : ℕ} (hn : n ≠ 0) (α : ℝ)
    (hsmall : ∀ p ∈ extraPrimes b n, (p:ℝ)^α < (p.totient:ℝ)) :
    HasSum (fun r : ℕ => extraKernel b n r * (r:ℝ)^α)
      (∏ p ∈ extraPrimes b n, (1 - (p:ℝ)^α / p.totient)⁻¹) := by
  let f (r : ℕ) := extraKernel b n r * (r:ℝ)^α
  let v (p : ℕ) := extraWeight b n p * (p:ℝ)^α
  have hlocal {p : ℕ} (hp : p.Prime) (j : ℕ) : f (p^j) = v p^j := by
    change primeWeight _ (p^j) * ((p^j : ℕ) : ℝ)^α = v p ^ j
    rw [primeWeight_pow _ hp, Nat.cast_pow, ← Real.rpow_pow_comm (by positivity)]
    exact (mul_pow _ _ _).symm
  have hv {p : ℕ} (hp : p.Prime) : 0 ≤ v p ∧ v p < 1 := by
    by_cases hm : p∈extraPrimes b n
    · obtain ⟨_,hpn,hpb⟩ := (extraPrimes_mem hn).mp hm
      have he : v p = (p:ℝ)^α / p.totient := by simp [v,extraWeight,hpn,hpb,div_eq_mul_inv,mul_comm]
      have htp : 0 < (p.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
      rw [he]
      exact ⟨by positivity, (div_lt_one htp).mpr (hsmall p hm)⟩
    · have he : ¬(p ∣ n ∧ ¬p ∣ b) := fun h => hm ((extraPrimes_mem hn).mpr ⟨hp,h⟩)
      simp [v, extraWeight, he]
  have hone : f 1 = 1 := by
    simp [f,(show extraKernel b n 1=1 from (primeWeight_mult _).1)]
  have hmul {a k : ℕ} (hc : a.Coprime k) : f (a*k) = f a*f k := by
    change primeWeight _ (a*k) * ((a*k : ℕ) : ℝ)^α = _ * _
    rw [(primeWeight_mult _).2 hc, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [f,extraKernel]
    ring
  have hsum {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖f (p^j)‖) := by
    simpa only [hlocal hp,Real.norm_eq_abs,abs_pow,abs_of_nonneg (hv hp).1] using
      (summable_geometric_of_lt_one (hv hp).1 (hv hp).2)
  have hres := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hone (@hmul) (@hsum) (extraPrimes b n)).2
  have supp : Function.support f ⊆ Nat.factoredNumbers (extraPrimes b n) := by
    intro r hr
    exact extraKernel_support hn (show extraKernel b n r ≠ 0 from
      fun hz => hr (show f r=0 by simp [f,hz]))
  have hall := (hasSum_subtype_iff_of_support_subset supp).mp hres
  have hfilter : (extraPrimes b n).filter Nat.Prime = extraPrimes b n :=
    filter_true_of_mem (fun p hp => ((extraPrimes_mem hn).mp hp).1)
  rw [hfilter] at hall
  convert hall using 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨hprime,hpn,hpb⟩ := (extraPrimes_mem hn).mp hp
  rw [tsum_congr (hlocal hprime), (hasSum_geometric_of_lt_one (hv hprime).1 (hv hprime).2).tsum_eq]
  simp [v,extraWeight,hpn,hpb,div_eq_mul_inv,mul_comm]

/-- The total mass is the special case α=0. -/
theorem hasSum_extraKernel {b n : ℕ} (hn : n ≠ 0)
    (hsmall : ∀ p ∈ extraPrimes b n, 1 < p.totient) :
    HasSum (fun r : ℕ => extraKernel b n r)
      (∏ p ∈ extraPrimes b n, (1 - (p.totient:ℝ)⁻¹)⁻¹) := by
  simpa using hasSum_extraKernel_moment hn 0 (fun p hp => by simpa using (show (1:ℝ)<p.totient by exact_mod_cast hsmall p hp))

/-- For every prime at least five the 11/20 moment has a convergent geometric factor. -/
theorem eleven_twentieths_lt_totient {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (p:ℝ)^(11/20:ℝ) < (p.totient:ℝ) := by
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
  have hpos : (0:ℝ) ≤ p := by positivity
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  apply (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤p) (by norm_num : (11/20:ℝ)≤2/3)).trans_lt
  apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hpos _) (by linarith) (by decide : (3:ℕ)≠0)).mp
  rw [← Real.rpow_mul_natCast hpos, show (2/3:ℝ)*(3:ℕ)=2 by norm_num,Real.rpow_two]
  nlinarith [sq_nonneg ((p:ℝ)-4), pow_nonneg (by linarith : (0:ℝ)≤p-4) 3]

/-- Exact finite Euler products in the paper's normalized middle-range bound. -/
theorem mainTerm_euler_lower {b n D L : ℕ} (hn : n ≠ 0) (hb : b ∣ n)
    (h5 : ∀ p ∈ extraPrimes b n, 5 ≤ p) (hL : 0 < L) (hLD : L ≤ D)
    {E c f₀ : ℝ} (hE : 0 ≤ E) (hcE : c ≤ E) (hf : f₀ ≤ mainTerm b D)
    (hlocal : ∀ r : ℕ, 2 ≤ r → r ≤ D →
      c - E * ((r : ℝ) / D)^(11/20:ℝ) ≤ mainTerm b (D/r) - Real.log r * coefficientSum b (D/r)) :
    let H := ∏ p ∈ extraPrimes b n, (1-(p.totient:ℝ)⁻¹)⁻¹
    let M := ∏ p ∈ extraPrimes b n, (1-(p:ℝ)^(11/20:ℝ)/p.totient)⁻¹
    c + min 0 (f₀-c) - E / (L : ℝ)^(11/20:ℝ) * (M/H-1/H) ≤ mainTerm n D/H := by
  apply mainTerm_moment_lower hb hL hLD (by norm_num) hE hcE _ _ hf hlocal
  · apply hasSum_extraKernel hn
    intro p h
    rw [Nat.totient_prime ((extraPrimes_mem hn).mp h).1]
    have := h5 p h
    omega
  · exact hasSum_extraKernel_moment hn _ (fun p h => eleven_twentieths_lt_totient ((extraPrimes_mem hn).mp h).1 (h5 p h))

end OMA.GoldbachMainTerm
