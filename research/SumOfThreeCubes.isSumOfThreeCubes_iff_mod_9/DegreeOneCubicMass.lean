import DegreeOnePrimeGrowth
import HBMTranslatedNorm

/-! Positive logarithmic harmonic mass of the projective root primes of every
irreducible integral binary cubic. A degree-one residue field maps the scaled
generator to an actual finite-field root. This needs no index-of-order bound. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open NumberField Finset Ideal PrimeDenominatorForms Polynomial
open scoped Classical

def HasRoot (a b c d : ℤ) (p : ℕ) : Prop :=
  (a:ZMod p)=0 ∨ ∃ r : ZMod p, (a:ZMod p)*r^3+b*r^2+c*r+d=0

private theorem root_of_degree (K : Type*) [Field K] [NumberField K] (a b c d : ℤ)
    (w : 𝓞 K) (hw : w^3+b*w^2+(a*c:ℤ)*w+(a^2*d:ℤ)=0)
    {p : ℕ} (hp : p.Prime) (h : 0<degreeCount K p) : HasRoot a b c d p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp h).1
  let I := P.1.1
  let : I.IsPrime := P.1.2.1
  let : I.LiesOver (span {(p:ℤ)}) := P.1.2.2
  have norm : I.absNorm=p := by
    rw [←Ideal.pow_inertiaDeg p I]
    change p^P.1.1.inertiaDeg ℤ = _
    rw [P.2,pow_one]
  have hc : Nat.card (𝓞 K ⧸ I)=p := by
    simpa only [absNorm_apply,Submodule.cardQuot_apply] using norm
  let : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let e := (ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp (by simpa only [Nat.card_eq_fintype_card] using hc)).symm
  let f : 𝓞 K →+* ZMod p := e.toRingHom.comp (Ideal.Quotient.mk I)
  have he := congrArg f hw
  simp only [map_add,map_mul,map_pow,map_intCast,map_zero,Int.cast_mul,Int.cast_pow] at he
  by_cases az : (a:ZMod p)=0
  · exact Or.inl az
  · refine Or.inr ⟨f w/(a:ZMod p),?_⟩
    field_simp
    linear_combination he

private theorem scaled_equation (a b c d : ℤ) :
    let θ := AdjoinRoot.root (polynomial a b c d)
    let w := (a:AdjoinRoot (polynomial a b c d))*θ
    w^3+b*w^2+(a*c:ℤ)*w+(a^2*d:ℤ)=0 := by
  let P := polynomial a b c d
  let θ := AdjoinRoot.root P
  have he : aeval θ P=0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  change aeval θ (C (a:ℚ)*X^3+C (b:ℚ)*X^2+C (c:ℚ)*X+C (d:ℚ))=0 at he
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,map_intCast] at he
  change ((a:AdjoinRoot P)*θ)^3+(b:AdjoinRoot P)*((a:AdjoinRoot P)*θ)^2+
    ((a*c:ℤ):AdjoinRoot P)*((a:AdjoinRoot P)*θ)+((a^2*d:ℤ):AdjoinRoot P)=0
  push_cast at he ⊢
  linear_combination (a:AdjoinRoot P)^2 * he

theorem cubic_prime_root_mass (a b c d : ℤ) (irr : Irreducible (polynomial a b c d)) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∃ b₀ : ℕ, ∃ A D : ℝ, 0<A ∧ ∀ j : ℕ, 0<j →
      Real.log (c₀*j) ≤ A*(∑ p ∈ (Nat.primesBelow (8^(j+b₀)+1)).filter
        (fun p => HasRoot a b c d p), (1:ℝ)/p) + D := by
  classical
  let P := polynomial a b c d
  let : Fact (Irreducible P) := ⟨irr⟩
  let K := AdjoinRoot P
  let : FiniteDimensional ℚ K := Module.Finite.of_basis (AdjoinRoot.powerBasis irr.ne_zero).basis
  let : NumberField K := NumberField.of_module_finite ℚ K
  let w : 𝓞 K := ⟨(a:K)*AdjoinRoot.root P,HBMTranslatedNorm.scaled_root_integral a b c d⟩
  have hw : w^3+b*w^2+(a*c:ℤ)*w+(a^2*d:ℤ)=0 := by
    apply Subtype.ext
    exact scaled_equation a b c d
  obtain ⟨c₀,hc,b₀,D,lower⟩ := positive_mass K
  let r : ℕ := Module.finrank ℤ (𝓞 K)
  refine ⟨c₀,hc,b₀,2*((r:ℝ)+1),D,by positivity,?_⟩
  intro j hj
  let S := Nat.primesBelow (8^(j+b₀)+1)
  have sumle : (∑ p ∈ S, (degreeCount K p:ℝ)/p) ≤
      ((r:ℝ)+1)*(∑ p ∈ S.filter (fun p => HasRoot a b c d p), (1:ℝ)/p) := by
    rw [mul_sum,sum_filter]
    apply sum_le_sum
    intro p hp
    have pp := Nat.prime_of_mem_primesBelow hp
    by_cases hr : HasRoot a b c d p
    · simp only [hr,if_true]
      have hdeg := degreeCount_le K pp
      have hb : (degreeCount K p:ℝ)≤(r:ℝ)+1 := by exact_mod_cast (Nat.le_succ_of_le hdeg)
      simp [div_eq_mul_inv]
      gcongr
    · have hzero : degreeCount K p=0 := Nat.eq_zero_of_not_pos (fun h => hr (root_of_degree K a b c d w hw pp h))
      simp [hr,hzero]
  calc
    _ ≤ _ := lower j hj
    _ ≤ _ := by dsimp [S] at sumle; linarith

#print axioms cubic_prime_root_mass
end ThreeCubesResearch.DegreeOnePrimeEuler
