import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite arithmetic and the exact linear-sieve margin in the moving-cubic argument. -/
namespace ThreeCubesResearch.UniformSemiprimeWeight

open SumOfThreeCubes
open scoped BigOperators Interval

/-- A positive weighted count on one squarefree integer permits at most two primes.
The entries are logarithms of its prime factors, in units of the roughness threshold. -/
theorem at_most_two {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    {v weight A : ℝ} (hv : 0<v) (hweight : 0<weight) (hsize : ∑ i ∈ S, t i ≤ A)
    (hcut : 1≤weight*(3-A/v))
    (hpos : 0<1-weight*∑ i ∈ S, max 0 (1-t i/v)) : S.card≤2 := by
  by_contra! h
  have hc : (3:ℝ)≤ S.card := by exact_mod_cast h
  have hsum : (S.card:ℝ)-(∑ i ∈ S, t i)/v ≤ ∑ i ∈ S, max 0 (1-t i/v) := by
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_div] using
      (Finset.sum_le_sum (s:=S) (fun i _ => le_max_right 0 (1-t i/v)))
  have h1 : 3-A/v≤∑ i ∈ S, max 0 (1-t i/v) :=
    (sub_le_sub hc (div_le_div_of_nonneg_right hsize hv.le)).trans hsum
  linarith [mul_le_mul_of_nonneg_left h1 hweight.le]

theorem vector_lower (a b u v l m : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hu : a≤u) (hv : b≤v) (hl : l≤a) (hm : m≤b) :
    l*v+u*m-u*v≤a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
    mul_nonneg (sub_nonneg.mpr hl) (hb.trans hv),
    mul_nonneg (ha.trans hu) (sub_nonneg.mpr hm)]

theorem richert_margin {s : ℝ} (hs : 0<s) :
    let v := 1+s
    let A := 3+7*s/4
    let weight := (9/10)*v/s
    1<weight*(3-A/v) ∧ 0<1-weight*s/v := by
  dsimp
  constructor <;> field_simp [ne_of_gt hs,show (1+s:ℝ)≠0 by linarith] <;> nlinarith

theorem integral_kernel {s t : ℝ} (hs : 2<s) (ht : 1≤t) (ht' : t≤ s-1) :
    (1-t/(s-1))/(t*(s-t)) =
      (1/s)*(1/t)+(1/s-1/(s-1))*(1/(s-t)) := by
  field_simp [show s≠0 by linarith,show t≠0 by linarith,
    show s-1≠0 by linarith,show s-t≠0 by linarith]
  ring

theorem normalized_margin {s : ℝ} (hs : 2<s) :
    (1/s)*Real.log (s-1)+(1/s-1/(s-1))*Real.log (s-1)=
      (Real.log (s-1)/s)*((s-2)/(s-1)) := by
  field_simp [show s≠0 by linarith,show s-1≠0 by linarith]
  ring

theorem weighted_integral {s : ℝ} (hs : 2<s) :
    (∫ t in (1:ℝ)..s-1, (1-t/(s-1))/(t*(s-t))) =
      (Real.log (s-1)/s)*((s-2)/(s-1)) := by
  have hi : (1:ℝ)≤ s-1 := by linarith
  have hx {t : ℝ} (ht : t ∈ Set.uIcc 1 (s-1)) : 1≤t ∧ t≤ s-1 := by
    simpa only [Set.uIcc_of_le hi,Set.mem_Icc] using ht
  have h₁ : ContinuousOn (fun t : ℝ => 1/t) (Set.uIcc 1 (s-1)) :=
    continuousOn_const.div continuousOn_id (fun t ht => by
      change t≠0; linarith [(hx ht).1])
  have h₂ : ContinuousOn (fun t : ℝ => 1/(s-t)) (Set.uIcc 1 (s-1)) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht => by
      change s-t≠0; linarith [(hx ht).2])
  have invBound : (∫ t in (1:ℝ)..s-1, 1/t)=Real.log (s-1) := by
    rw [integral_one_div_of_pos (by norm_num) (by linarith),div_one]
  have reflect : (∫ t in (1:ℝ)..s-1, 1/(s-t))=Real.log (s-1) := by
    rw [intervalIntegral.integral_comp_sub_left (f:=fun t : ℝ => 1/t) s,
      show s-(s-1)=1 by ring]
    exact invBound
  calc
    _ = ∫ t in (1:ℝ)..s-1,
        (1/s)*(1/t)+(1/s-1/(s-1))*(1/(s-t)) :=
      intervalIntegral.integral_congr (fun t ht => integral_kernel hs (hx ht).1 (hx ht).2)
    _ = _ := by
      rw [intervalIntegral.integral_add (h₁.intervalIntegrable.const_mul _)
        (h₂.intervalIntegrable.const_mul _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,invBound,reflect,normalized_margin hs]

/-- A failed prime cancellation is witnessed on the original target or after
one smaller prime twist if a represented multiplier has two distinct primes. -/
theorem two_prime_failure {n : ℤ} (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q<p) (no : ¬IsSumOfThreeCubes n)
    (yes : IsSumOfThreeCubes (((p*q:ℕ):ℤ)^3*n)) :
    (¬IsSumOfThreeCubes n ∧ IsSumOfThreeCubes ((q:ℤ)^3*n)) ∨
    (q.Prime ∧ p.Prime ∧ q<p ∧ ¬IsSumOfThreeCubes ((q:ℤ)^3*n) ∧
       IsSumOfThreeCubes ((p:ℤ)^3*((q:ℤ)^3*n))) := by
  by_cases h : IsSumOfThreeCubes ((q:ℤ)^3*n)
  · exact Or.inl ⟨no,h⟩
  · refine Or.inr ⟨hq,hp,hqp,h,?_⟩
    simpa only [Nat.cast_mul,mul_pow,mul_assoc] using yes

end ThreeCubesResearch.UniformSemiprimeWeight
