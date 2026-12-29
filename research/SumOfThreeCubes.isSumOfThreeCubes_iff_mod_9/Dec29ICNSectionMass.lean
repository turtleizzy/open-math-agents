import Mathlib

/-! Harmonic divergence of primes in any invertible residue class by
dominated convergence and the pole estimate in PrimesInAP. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q] (a : ZMod q)

def harmonic (n : ℕ) : ℝ := if n.Prime ∧ (n:ZMod q)=a then 1/(n:ℝ) else 0

private def term (s : ℝ) (n : ℕ) : ℝ := (s-1)*(residueClass a n/(n:ℝ)^s)

private theorem term_nonneg {s : ℝ} (hs : 1<s) (n : ℕ) : 0≤term a s n :=
  mul_nonneg (sub_nonneg.mpr hs.le)
    (div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg (by positivity) _))

private theorem term_prime {s : ℝ} {n : ℕ} (h : n.Prime) : term a s n ≤ harmonic a n := by
  by_cases r : (n:ZMod q)=a
  · have pos : (0:ℝ)<n := by exact_mod_cast h.pos
    have div := Real.add_one_le_exp (Real.log n*(s-1))
    rw [←Real.rpow_def_of_pos pos,Real.rpow_sub pos,Real.rpow_one] at div
    have d := (le_div_iff₀ pos).mp div
    simp only [harmonic,h,r,true_and,ite_true,term,residueClass,Set.indicator_of_mem
      (show n ∈ {m : ℕ | (m:ZMod q)=a} from r),vonMangoldt_apply_prime h]
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) pos]
    linarith
  simp [term,harmonic,residueClass,Set.indicator,r]

private theorem term_bound {s : ℝ} (hs : s ∈ Set.Ioc 1 2) (n : ℕ) :
    ‖term a s n‖ ≤ harmonic a n + (if n.Prime then 0 else residueClass a n)/n := by
  rw [Real.norm_of_nonneg (term_nonneg a hs.1 n)]
  by_cases h : n.Prime
  · rw [if_pos h,zero_div,add_zero]
    exact term_prime a h
  rw [if_neg h,show harmonic a n=0 by simp [harmonic,h],zero_add]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [term]
  unfold term
  calc
    _ ≤ residueClass a n/(n:ℝ)^s :=
      mul_le_of_le_one_left
        (div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg (by positivity) _))
        (by linarith [hs.2])
    _ ≤ _ := by
      refine div_le_div_of_nonneg_left (residueClass_nonneg a _) (by positivity) ?_
      conv_lhs => rw [←Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs.1.le

private theorem term_limit (n : ℕ) :
    Tendsto (term a · n) (𝓝[>] 1) (𝓝 0) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [term]
  have cont : ContinuousAt (term a · n) 1 := by
    unfold term
    fun_prop (disch := positivity)
  simpa [term] using cont.continuousWithinAt (s:=Set.Ioi (1:ℝ)) |>.tendsto

theorem harmonic_diverges (ha : IsUnit a) : ¬Summable (harmonic a) := by
  intro H
  have lim : Tendsto (fun s => ∑' n, term a s n) (𝓝[>] 1) (𝓝 0) := by
    have e : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioc 1 2 := Ioc_mem_nhdsGT one_lt_two
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (f:=term a)
      (g:=fun _ => 0) (H.add (summable_residueClass_non_primes_div a))
      (term_limit a) (e.mono fun _ hs => term_bound a hs)
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  let b := (q.totient:ℝ)⁻¹
  have lb : Tendsto (fun s : ℝ => b-(s-1)*C) (𝓝[>] 1) (𝓝 b) := by
    have cont : ContinuousAt (fun s : ℝ => b-(s-1)*C) 1 := by fun_prop
    simpa using cont.continuousWithinAt (s:=Set.Ioi (1:ℝ)) |>.tendsto
  have hi : 0<b := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  apply hi.not_ge
  refine le_of_tendsto_of_tendsto lb lim ?_
  have e : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioc 1 2 := Ioc_mem_nhdsGT one_lt_two
  filter_upwards [e] with s hs
  change b-(s-1)*C ≤ ∑' n, (s-1)*(residueClass a n/(n:ℝ)^s)
  rw [tsum_mul_left]
  have pos := sub_pos.mpr hs.1
  have h := mul_le_mul_of_nonneg_left (hC hs) pos.le
  rw [mul_sub,mul_div_cancel₀ _ pos.ne'] at h
  exact h

#print axioms harmonic_diverges
end ThreeCubesResearch.ICN.Section
