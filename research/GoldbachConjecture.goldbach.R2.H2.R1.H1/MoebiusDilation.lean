import Mathlib

namespace OMA.GoldbachMainTerm.Dilation

open Filter Finset
open scoped Topology

/-- Abel's inequality on one moving interval with a decreasing positive weight. -/
theorem abel_block {a f : ℕ → ℝ} {l u : ℕ} {B δ : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hA : ∀ i, l ≤ i → |∑ j ∈ range i, a j| ≤ δ)
    (hf : ∀ i ∈ Ioc l u, 0 ≤ f i ∧ f i ≤ B)
    (hanti : ∀ i, l < i → i < u → f (i+1) ≤ f i) :
    |∑ i ∈ Ioc l u, f i * a i| ≤ 3*B*δ := by
  by_cases h : l < u
  swap
  · rw [Ioc_eq_empty h, sum_empty, abs_zero]; positivity
  let A (t : ℕ) := ∑ j ∈ range t, a j
  have hru := hf u (mem_Ioc.mpr ⟨h,le_rfl⟩)
  have hrl := hf (l+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
  have h1 : |f u * A (u+1)| ≤ B*δ := by
    rw [abs_mul, abs_of_nonneg hru.1]; exact mul_le_mul hru.2 (hA (u+1) (by omega)) (abs_nonneg _) hB
  have h2 : |f (l+1) * A (l+1)| ≤ B*δ := by
    rw [abs_mul, abs_of_nonneg hrl.1]; exact mul_le_mul hrl.2 (hA (l+1) (by omega)) (abs_nonneg _) hB
  have h3 : |∑ i ∈ Ioc l (u-1), (f (i+1)-f i) * A (i+1)| ≤ B*δ := by
    calc
      _ ≤ ∑ i ∈ Ioc l (u-1), |(f (i+1)-f i) * A (i+1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ioc l (u-1), (f i-f (i+1))*δ := by
        apply sum_le_sum; intro i hi
        obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
        have hdec := hanti i hi₁ (by omega)
        rw [abs_mul, abs_of_nonpos (by linarith : f (i+1)-f i ≤ 0), neg_sub]
        exact mul_le_mul_of_nonneg_left (hA _ (by omega)) (by linarith)
      _ = (f (l+1)-f u)*δ := by
        rw [← sum_mul, ← Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ u)]
        have ht := sum_Ico_sub (fun i => -f i) (show l+1 ≤ u by omega)
        simpa only [neg_sub_neg] using congrArg (fun x : ℝ => x*δ) ht
      _ ≤ B*δ := mul_le_mul_of_nonneg_right (by linarith) hδ
  have hab := sum_Ioc_by_parts f a h
  simp only [smul_eq_mul] at hab
  rw [hab]
  have htri := abs_sub (f u*A (u+1)-f (l+1)*A (l+1))
    (∑ i ∈ Ioc l (u-1), (f (i+1)-f i)*A (i+1))
  have htri' := abs_sub (f u*A (u+1)) (f (l+1)*A (l+1))
  change |f u*A (u+1)-f (l+1)*A (l+1)-
    ∑ i ∈ Ioc l (u-1), (f (i+1)-f i)*A (i+1)| ≤ _
  linarith

def band (N j : ℕ) : Finset ℕ := Ioc (N/2^(j+1)) (N/2^j)

private theorem dyad_positive {N j d : ℕ} (h : d ∈ band N j) :
    0<d ∧ d ≤ N ∧ d*2^j ≤ N ∧ N < d*2^(j+1) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  exact ⟨(Nat.zero_le _).trans_lt hl, hu.trans (Nat.div_le_self _ _), (Nat.le_div_iff_mul_le (by positivity)).mp hu,
    (Nat.div_lt_iff_lt_mul (by positivity)).mp hl⟩

theorem band_pow_bounds {N j d : ℕ} (h : d ∈ band N j) :
    (2:ℝ)^j ≤ (N:ℝ)/d ∧ (N:ℝ)/d ≤ (2:ℝ)^(j+1) := by
  obtain ⟨hd,_,h₁,h₂⟩ := dyad_positive h
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  rw [le_div_iff₀ hd', div_le_iff₀ hd']
  constructor
  · rw [mul_comm]; exact_mod_cast h₁
  · rw [mul_comm]; exact_mod_cast h₂.le

theorem monotone_band_limit {a : ℕ → ℝ}
    (ha : Tendsto (fun i => ∑ j ∈ range i, a j) atTop (𝓝 0))
    (F : ℝ → ℝ) (hf : MonotoneOn F (Set.Ici 1)) (hpos : ∀ y, 1 ≤ y → 0 ≤ F y)
    (j : ℕ) :
    Tendsto (fun N : ℕ => ∑ d ∈ band N j, a d * F ((N:ℝ)/d)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  let B := F ((2:ℝ)^(j+1))
  have hB : 0≤B := hpos _ (one_le_pow₀ (by norm_num))
  let δ := ε/(4*(B+1))
  have hδ : 0<δ := div_pos hε (by positivity)
  obtain ⟨K,hK⟩ := ha δ hδ
  refine ⟨K*2^(j+1), fun N hN => ?_⟩
  have hNK := (Nat.le_div_iff_mul_le (by positivity : 0<2^(j+1))).mpr hN
  have hf' (i : ℕ) (hi : i∈band N j) : 1 ≤ (N:ℝ)/i :=
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans (band_pow_bounds hi).1
  have h := abel_block (a:=a) (f:=fun i => F ((N:ℝ)/i)) (B:=B) (δ:=δ)
    (l:=N/2^(j+1)) (u:=N/2^j) hδ.le hB
    (fun i hi => by simpa [Real.dist_eq] using (hK i (hNK.trans hi)).le)
    (fun i hi => ⟨hpos _ (hf' i hi), hf (hf' i hi) (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : (1:ℝ) ≤ 2^(j+1)) (band_pow_bounds hi).2⟩)
    (fun i hi hu => by
      have hi1 : i+1 ∈ band N j := mem_Ioc.mpr ⟨by omega,by omega⟩
      have hi0 : i ∈ band N j := mem_Ioc.mpr ⟨hi,by omega⟩
      apply hf (hf' _ hi1) (hf' _ hi0)
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (dyad_positive hi0).1)
      exact_mod_cast Nat.le_succ i)
  rw [dist_zero_right, Real.norm_eq_abs]
  calc
    _ = |∑ i ∈ band N j, F ((N:ℝ)/i)*a i| := by simp_rw [mul_comm (a _)]
    _ ≤ 3*B*δ := h
    _ < ε := by
      have hval : δ*(4*(B+1))=ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg hB hδ.le]

#print axioms monotone_band_limit

end OMA.GoldbachMainTerm.Dilation
