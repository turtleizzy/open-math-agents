import HBMTranslatedHeckeClassFilter
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.Data.Nat.Sqrt

/-! Uniformly negligible prime powers in the Hecke prime-ideal theorem.
The estimate removes every pair (P,k) whose rational norm (NP)^k is
composite. It includes higher residue degree and all k≥2, with arbitrary
finite and infinite characters of modulus at most one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrimePowers
open Finset NumberField
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

private def above (K : Type*) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  if p.Prime then IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K) else ∅

private theorem fiber_bound (p : ℕ) : (above K p).card≤Module.finrank ℚ K := by
  by_cases hp : p.Prime
  · have pp := Nat.prime_iff_prime_int.1 hp
    have n : Ideal.span {(p:ℤ)}≠⊥ := by rw [ne_eq,Ideal.span_singleton_eq_bot];exact pp.ne_zero
    let : (Ideal.span {(p:ℤ)}).IsMaximal := ((Ideal.span_singleton_prime pp.ne_zero).2 pp).isMaximal n
    rw [above,if_pos hp]
    exact Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K n
  · simp [above,hp]

theorem base_count {X : ℕ} (U : Finset (Ideal (𝓞 K)×ℕ))
    (source : ∀ v∈U,v.1.IsMaximal ∧ 0<v.2 ∧ v.1.absNorm^v.2≤X ∧ ¬(v.1.absNorm^v.2).Prime) :
    (U.image Prod.fst).card≤X.sqrt*Module.finrank ℚ K := by
  let V := (Icc 1 X.sqrt).biUnion (above K)
  have sub : U.image Prod.fst⊆V := by
    rintro P hP;obtain ⟨⟨P,k⟩,vk,rfl⟩ := mem_image.1 hP
    obtain ⟨maxi,kp,bound,np⟩ := source (P,k) vk
    let : P.IsMaximal := maxi
    obtain ⟨p,e,ep,pm,pp,norm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    change P.absNorm^k≤X at bound
    change ¬(P.absNorm^k).Prime at np
    rw [norm,←pow_mul] at bound np
    have e2 : 2≤e*k := by
      have p1 : 0<e*k := Nat.mul_pos ep kp
      by_contra! hn;have h : e*k=1 := by omega
      simpa [h,pp] using np
    have into : p≤X.sqrt := Nat.le_sqrt'.2 ((Nat.pow_le_pow_right pp.pos e2).trans bound)
    apply mem_biUnion.2;refine ⟨p,mem_Icc.2 ⟨pp.pos,into⟩,?_⟩
    rw [above,if_pos pp]
    have pint := Nat.prime_iff_prime_int.1 pp
    have nn : Ideal.span {(p:ℤ)}≠⊥ := by rw [ne_eq,Ideal.span_singleton_eq_bot];exact pint.ne_zero
    let : (Ideal.span {(p:ℤ)}).IsMaximal := ((Ideal.span_singleton_prime pint.ne_zero).2 pint).isMaximal nn
    apply (IsDedekindDomain.mem_primesOverFinset_iff nn (𝓞 K)).2
    refine ⟨maxi.isPrime,(Ideal.liesOver_span_iff maxi.ne_top pint).2 ?_⟩
    simpa using pm
  calc
    (U.image Prod.fst).card≤V.card := card_le_card sub
    _ ≤ ∑ _p∈Icc 1 X.sqrt,Module.finrank ℚ K :=
      card_biUnion_le.trans (sum_le_sum fun p _ => fiber_bound p)
    _ = _ := by simp

theorem log_powers {N X : ℕ} (np : 0<N) (xp : 0<X) (E : Finset ℕ)
    (admissible : ∀ k∈E,0<k ∧ N^k≤X) : ∑ _k∈E,Real.log N≤Real.log X := by
  by_cases ne : E.Nonempty
  · let m := E.max' ne
    have card : E.card ≤ m := by
      have sub : E⊆Icc 1 m := fun k h => mem_Icc.2 ⟨(admissible k h).1,E.le_max' _ h⟩
      simpa using card_le_card sub
    have lm : (m:ℝ)*Real.log N≤Real.log X := by
      rw [←Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (admissible m (E.max'_mem ne)).2
    simpa using (mul_le_mul_of_nonneg_right (by exact_mod_cast card : (E.card:ℝ) ≤ m)
      (Real.log_nonneg (by exact_mod_cast np : (1:ℝ)≤N))).trans lm
  · simp [not_nonempty_iff_eq_empty.1 ne,Real.log_nonneg (by exact_mod_cast xp : (1:ℝ)≤X)]

theorem contribution {X : ℕ} (xp : 0<X) (U : Finset (Ideal (𝓞 K)×ℕ))
    (source : ∀ v∈U,v.1.IsMaximal ∧ 0<v.2 ∧ v.1.absNorm^v.2≤X ∧ ¬(v.1.absNorm^v.2).Prime)
    (χ : Ideal (𝓞 K)×ℕ→ℂ) (unit : ∀ v∈U,‖χ v‖≤1) :
    ‖∑ v∈U,χ v*(Real.log v.1.absNorm:ℂ)‖≤(X.sqrt:ℝ)*Module.finrank ℚ K*Real.log X := by
  let V := U.image Prod.fst
  have pos (P : Ideal (𝓞 K)) (h : P.IsMaximal) : 0<P.absNorm := by
    let : P.IsMaximal := h
    obtain ⟨p,e,_,_,pp,eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    rw [eq];exact Nat.pow_pos pp.pos
  have fiber (P : Ideal (𝓞 K)) (hP : P∈V) :
      (∑ v∈U.filter (fun v => v.1=P),Real.log v.1.absNorm)≤Real.log X := by
    let E := U.filter (fun v => v.1=P)
    obtain ⟨v,hv,ev⟩ := mem_image.1 hP
    have np : 0<P.absNorm := ev ▸ pos v.1 (source v hv).1
    rw [show (∑ v∈E,Real.log v.1.absNorm)=(∑ _k∈E.image Prod.snd,Real.log P.absNorm) by
      rw [sum_image (fun x hx y hy hs => Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) hs)]
      exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]]
    apply log_powers np xp
    rintro k hk;obtain ⟨v,hv,rfl⟩ := mem_image.1 hk
    obtain ⟨inU,eq⟩ := mem_filter.1 hv
    exact ⟨(source v inU).2.1,eq ▸ (source v inU).2.2.1⟩
  calc
    _ ≤ ∑ v∈U,‖χ v*(Real.log v.1.absNorm:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ v∈U,Real.log v.1.absNorm := sum_le_sum fun v hv => by
      have l := Real.log_nonneg (by exact_mod_cast pos v.1 (source v hv).1 : (1:ℝ)≤v.1.absNorm)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
      simpa using mul_le_mul_of_nonneg_right (unit v hv) l
    _ ≤ ∑ _v∈V,Real.log X := by
      rw [←sum_fiberwise_of_maps_to (t:=V) (fun v (hv:v∈U) => mem_image_of_mem Prod.fst hv)]
      exact sum_le_sum fiber
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast base_count U source)
        (Real.log_nonneg (by exact_mod_cast xp : (1:ℝ)≤X))

#print axioms base_count
#print axioms contribution
end ThreeCubesResearch.HBMTranslatedHeckePrimePowers
