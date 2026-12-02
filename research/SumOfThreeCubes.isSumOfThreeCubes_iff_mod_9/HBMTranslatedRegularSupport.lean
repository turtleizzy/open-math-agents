import HBMTranslatedPrimitivePrime

/-! Squarefree divisors of primitive affine lattice points automatically
have squarefree rational norm off the explicit bad primes. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRegularSupport
open scoped Classical
open NumberField PrimeDenominatorForms HBMTranslatedNormIdeal HBMTranslatedPrimitivePrime HBMTranslatedSieveIdeal
variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K
local notation "U" => gen a b c d

theorem squarefree_norm (x y : ℤ) (xy : x.natAbs.Coprime y.natAbs) (I : Ideal O)
    (sq : Squarefree I) (mem : (a:O)*x+U*y∈I)
    (good : ∀ p : ℕ,p.Prime → p∣I.absNorm → IsUnit (a:ZMod p) ∧ IsUnit (RingOfIntegers.exponent U:ZMod p)) :
    Squarefree I.absNorm := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (sq.ne_zero rfl).elim
  | h₂ I unit =>
    rw [Ideal.isUnit_iff.1 unit,Ideal.absNorm_top]
    exact squarefree_one
  | h₃ J P _ prime ih =>
    let : P.IsMaximal := (Ideal.isPrime_of_prime prime).isMaximal prime.ne_zero
    obtain ⟨p,e,ep,pP,pp,norm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have pe : p∣P.absNorm := norm ▸ dvd_pow_self p ep.ne'
    have divJ : J∣P*J := dvd_mul_left _ _
    have divP : P∣P*J := dvd_mul_right _ _
    have mJ := (Ideal.dvd_iff_le.1 divJ) mem
    have mP := (Ideal.dvd_iff_le.1 divP) mem
    have nJ := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 divJ)
    have nP := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 divP)
    obtain ⟨ha,hc⟩ := good p pp (pe.trans nP)
    obtain ⟨np,_⟩ := degree_one a b c d pp ha hc P (Ideal.isPrime_of_prime prime).ne_top pP xy mP
    have cop : p.Coprime J.absNorm := by
      apply pp.coprime_iff_not_dvd.2
      intro pd
      obtain ⟨T,Tm,below,dv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' pp J pd
      have pT : (p:O)∈T := by
        have h : (p:ℤ)∈T.under ℤ := below.symm ▸ Ideal.mem_span_singleton_self _
        simpa [Ideal.under,Ideal.mem_comap,algebraMap_int_eq] using h
      have eq := unique a b c d pp ha hc (Ideal.isPrime_of_prime prime).ne_top Tm.ne_top pP pT xy mP
        ((Ideal.dvd_iff_le.1 dv) mJ)
      exact prime.not_isUnit ((squarefree_mul_iff.1 sq).1 (dvd_refl P) (eq ▸ dv))
    rw [map_mul,np,Nat.squarefree_mul_iff]
    exact ⟨cop,pp.squarefree,ih (sq.squarefree_of_dvd divJ) mJ (fun p pr h => good p pr (h.trans nJ))⟩

/-- For normalized ideals in the translated sequence, primality of the
ideal and primality of its rational norm agree off the fixed bad primes. -/
theorem prime_norm {M : ℕ} (r s x y : ℤ) (xy : (r+M*x:ℤ).natAbs.Coprime (s+M*y:ℤ).natAbs)
    (good : ∀ p : ℕ,p.Prime → p∣(sieveIdeal a b c d M r s x y).absNorm →
      IsUnit (a:ZMod p) ∧ IsUnit (RingOfIntegers.exponent U:ZMod p)) :
    let A := sieveIdeal a b c d M r s x y
    Prime A ↔ A.absNorm.Prime := by
  let A := sieveIdeal a b c d M r s x y
  change Prime A ↔ A.absNorm.Prime
  constructor
  · intro prime
    let : A.IsMaximal := (Ideal.isPrime_of_prime prime).isMaximal prime.ne_zero
    obtain ⟨p,e,ep,pa,pp,h⟩ := Ideal.exists_prime_and_absNorm_eq_pow A
    obtain ⟨ha,hc⟩ := good p pp (h ▸ dvd_pow_self p ep.ne')
    have mem : elt a b c d (r+M*x) (s+M*y)∈A := by
      rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le,product]
      exact dvd_mul_left _ _
    have eq := (degree_one a b c d pp ha hc A (Ideal.isPrime_of_prime prime).ne_top pa xy mem).1
    exact eq.symm ▸ pp
  · intro pnorm
    exact UniqueFactorizationMonoid.irreducible_iff_prime.1 (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).2 pnorm))
#print axioms squarefree_norm
#print axioms prime_norm
end ThreeCubesResearch.HBMTranslatedRegularSupport
