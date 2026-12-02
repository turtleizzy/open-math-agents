import HBMTranslatedHeckeGlobalHarmonicSaving

/-! Any Euler factor differing from the principal factor supplies the
coprime-norm ideal witness for global angular saving. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrimeHarmonicDetector
open NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeWeight HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem detect (q : ℕ) [NeZero q] (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (different : imprimitive (modulus (K:=K) q).val ν≠imprimitive (modulus (K:=K) q).val 1) :
    ∃ A : NZ K,q.Coprime (norm K A) ∧ amplitude (modulus (K:=K) q).val ν A≠1 := by
  obtain ⟨P,dp⟩:=Function.ne_iff.1 different
  have ca : P.val.val⊔(modulus (K:=K) q).val=⊤ := by
    by_contra no;apply dp;simp [imprimitive,no]
  let _ : P.val.val.IsMaximal:=P.property
  obtain ⟨p,n,np,pm,pp,pow⟩:=Ideal.exists_prime_and_absNorm_eq_pow P.val.val
  have pnot : ¬p∣q := by
    rintro ⟨k,hk⟩
    have qm : (q:𝓞 K)∈P.val.val := by rw [hk,Nat.cast_mul];exact Ideal.mul_mem_right _ _ pm
    have qe : (modulus (K:=K) q).val≤P.val.val := (Ideal.span_singleton_le_iff_mem _).2 qm
    rw [sup_eq_left.2 qe] at ca
    exact P.property.ne_top ca
  refine ⟨P.val,?_,?_⟩
  · change q.Coprime P.val.val.absNorm
    rw [pow];exact (pp.coprime_iff_not_dvd.2 pnot).symm.pow_right _
  · change imprimitive (modulus (K:=K) q).val ν P≠1
    exact fun h => dp (h.trans (by simp [imprimitive,ca]))

#print axioms detect
end ThreeCubesResearch.HBMTranslatedHeckePrimeHarmonicDetector
