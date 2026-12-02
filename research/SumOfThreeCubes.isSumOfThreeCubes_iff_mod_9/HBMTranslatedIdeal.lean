import HBMTranslatedNorm
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! Exact norm of the common ideal in the application of HBM (2004), (1.1),
for primitive cubics with coprime endpoint coefficients. -/
namespace ThreeCubesResearch.HBMTranslatedIdeal
open Ideal NumberField PrimeDenominatorForms HBMTranslatedNorm

theorem pair_product {S : Type*} [CommRing S] (a d x : S) (cop : IsCoprime a d)
    (div : x∣a*d) : span {a,x}*span {d,x}=span {x} := by
  apply le_antisymm
  · simp only [span_insert,Ideal.sup_mul,Ideal.mul_sup,span_singleton_mul_span_singleton,
      sup_le_iff,span_singleton_le_span_singleton]
    exact ⟨⟨div,dvd_mul_right x d⟩,dvd_mul_left x a,dvd_mul_right x x⟩
  · rw [span_singleton_le_iff_mem]
    obtain ⟨u,v,eq⟩ := cop
    have ax : a*x∈span {a,x}*span {d,x} := Ideal.mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    have dx : x*d∈span {a,x}*span {d,x} := Ideal.mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    have sum := Ideal.add_mem _ (Ideal.mul_mem_left _ u ax) (Ideal.mul_mem_left _ v dx)
    rwa [show u*(a*x)+v*(x*d)=x by linear_combination x*eq] at sum

private theorem numeric {a d I J : ℕ} (cop : a.Coprime d) (divI : I∣a^3)
    (divJ : J∣d^3) (prod : I*J=a^2*d) : I=a^2 := by
  have left : I.Coprime d := Nat.Coprime.of_dvd_left divI (cop.pow_left _)
  have right : (a^2).Coprime J := Nat.Coprime.of_dvd_right divJ ((cop.pow_left _).pow_right _)
  apply Nat.dvd_antisymm
  · exact left.dvd_of_dvd_mul_right (prod ▸ dvd_mul_right I J)
  · exact right.dvd_of_dvd_mul_right (prod.symm ▸ dvd_mul_right (a^2) d)

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_norm {a d : ℤ} (u : 𝓞 K) (cop : IsCoprime a d) (div : u∣(a:𝓞 K)*d)
    (dim : Module.finrank ℤ (𝓞 K)=3) (norm : Algebra.norm ℤ u=a^2*d) :
    (span {(a:𝓞 K),u}).absNorm=a.natAbs^2 := by
  have copS : IsCoprime (a:𝓞 K) (d:𝓞 K) := by simpa using cop.map (Int.castRingHom (𝓞 K))
  have eq := congrArg Ideal.absNorm (pair_product (a:𝓞 K) (d:𝓞 K) u copS div)
  have adiv (b : ℤ) : (span {(b:𝓞 K),u}).absNorm ∣ b.natAbs^3 := by
    have h := absNorm_dvd_absNorm_of_le (show span {(b:𝓞 K)} ≤ span {(b:𝓞 K),u} from
      Ideal.span_mono (by simp))
    have e : Algebra.norm ℤ (b:𝓞 K)=b^3 := by
      change Algebra.norm ℤ (algebraMap ℤ (𝓞 K) b)=b^3
      rw [Algebra.norm_algebraMap,dim]
    simpa [e] using h
  apply numeric (J:=(span {(d:𝓞 K),u}).absNorm) (by
    exact Int.isCoprime_iff_gcd_eq_one.1 cop) (adiv a) (adiv d)
  simpa only [map_mul,absNorm_span_singleton,norm,Int.natAbs_mul,Int.natAbs_pow] using eq

#print axioms pair_product
#print axioms ideal_norm
end ThreeCubesResearch.HBMTranslatedIdeal
