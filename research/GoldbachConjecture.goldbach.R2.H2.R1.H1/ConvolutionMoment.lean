import ConvolutionSums

namespace OMA.GoldbachMainTerm

open Finset

/-- A normalized lower bound with the term at r = 1 kept separate. H is the
total mass and M the unnormalized α-moment. The required pointwise inequalities
only concern indices 2 through D. -/
theorem mainTerm_moment_lower {b n D L : ℕ} (hb : b ∣ n)
    (hL : 0 < L) (hLD : L ≤ D) {α E c f₀ H M : ℝ}
    (hα : 0 ≤ α) (hE : 0 ≤ E) (hcE : c ≤ E)
    (hH : HasSum (fun r : ℕ => extraKernel b n r) H)
    (hM : HasSum (fun r : ℕ => extraKernel b n r * (r : ℝ)^α) M)
    (hf : f₀ ≤ mainTerm b D)
    (hlocal : ∀ r : ℕ, 2 ≤ r → r ≤ D →
      c - E * ((r : ℝ) / D)^α ≤ mainTerm b (D/r) - Real.log r * coefficientSum b (D/r)) :
    c + min 0 (f₀-c) - E / (L : ℝ)^α * (M/H - 1/H) ≤ mainTerm n D / H := by
  let h := extraKernel b n
  let K := E / (L : ℝ)^α
  let v (r : ℕ) := mainTerm b (D/r) - Real.log r * coefficientSum b (D/r)
  have hD := hL.trans_le hLD
  have hlr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hdr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hu : h 1 = 1 := (primeWeight_mult (extraWeight b n)).1
  have hz : h 0 = 0 := ArithmeticFunction.map_zero
  change HasSum h H at hH
  change HasSum (fun r : ℕ => h r * (r : ℝ)^α) M at hM
  have hpos (r : ℕ) : 0 ≤ h r := extraKernel_nonneg b n r
  have hone : 1 ≤ H := by
    have hh := hH.summable.sum_le_tsum ({1} : Finset ℕ) (fun r _ => hpos r)
    simpa only [sum_singleton,hu,hH.tsum_eq] using hh
  have hsum : HasSum (fun r => h r * v r) (mainTerm n D) := by
    rw [mainTerm_convolution hb]
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    by_cases hr0 : r=0
    · simp [hr0,hz]
    · have hrD : D < r := by simp only [mem_Ioc] at hr; omega
      simp [v, Nat.div_eq_of_lt hrD, mainTerm, coefficientSum]
  have point (r : ℕ) (hr : 2 ≤ r) : c-K*(r:ℝ)^α ≤ v r := by
    have hrpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hratio : E*((r : ℝ)/D)^α ≤ K*(r : ℝ)^α := by
      rw [Real.div_rpow hrpos.le hdr.le]
      dsimp [K]
      have hpow := Real.rpow_le_rpow hlr.le (show (L:ℝ) ≤ D by exact_mod_cast hLD) hα
      have hnon : 0 ≤ E*(r:ℝ)^α := mul_nonneg hE (Real.rpow_nonneg hrpos.le _)
      calc
        _ = (E*(r:ℝ)^α)/(D:ℝ)^α := by ring
        _ ≤ (E*(r:ℝ)^α)/(L:ℝ)^α := div_le_div_of_nonneg_left hnon (Real.rpow_pos_of_pos hlr _) hpow
        _ = _ := by ring
    by_cases hrd : r ≤ D
    · exact (sub_le_sub_left hratio c).trans (hlocal r hr hrd)
    · have hv : v r=0 := by simp [v,Nat.div_eq_of_lt (by omega : D<r),mainTerm,coefficientSum]
      rw [hv]
      have hlarge : 1 ≤ ((r:ℝ)/D)^α := Real.one_le_rpow
        ((one_le_div hdr).mpr (by exact_mod_cast (by omega : D ≤ r))) hα
      linarith [mul_le_mul_of_nonneg_left hlarge hE]
  have hcomp : H*c-K*M+(f₀-c+K) ≤ mainTerm n D := by
    apply hasSum_le _ (((hH.mul_right c).sub (hM.mul_left K)).add (hasSum_ite_eq (1 : ℕ) (f₀-c+K))) hsum
    intro r
    change h r*c - K*(h r*(r:ℝ)^α) + (if r=1 then f₀-c+K else 0) ≤ h r*v r
    by_cases h1 : r=1
    · subst r
      simpa [hu,v] using (show f₀ ≤ mainTerm b D from hf)
    · rw [if_neg h1, add_zero]
      by_cases h0 : r=0
      · simp [h0,hz]
      · have hh := mul_le_mul_of_nonneg_left (point r (by omega)) (hpos r)
        linarith only [hh]
  have hHpos : 0 < H := by linarith
  apply (le_div_iff₀ hHpos).mpr
  change (c + min 0 (f₀-c) - K * (M/H-1/H))*H ≤ _
  have hmin : min 0 (f₀-c) * H ≤ f₀-c := calc
    _ ≤ min 0 (f₀-c)*1 := mul_le_mul_of_nonpos_left hone (min_le_left ..)
    _ ≤ _ := by simpa only [mul_one] using min_le_right (0:ℝ) (f₀-c)
  have he : (c+min 0 (f₀-c)-K*(M/H-1/H))*H = H*c+min 0 (f₀-c)*H-K*(M-1) := by
    field_simp
  linarith only [he,hmin,hcomp]

end OMA.GoldbachMainTerm
