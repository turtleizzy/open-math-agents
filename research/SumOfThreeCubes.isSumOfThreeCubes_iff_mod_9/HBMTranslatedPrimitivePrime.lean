import HBMTranslatedSieveIdeal

/-! Good rational primes of a primitive cubic norm lattice choose exactly
one degree-one ideal. This is the algebraic content of HBM (2002) Lemma 2.2
on the translated sequence, away from the conductor and endpoints. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPrimitivePrime
open scoped Classical
open NumberField PrimeDenominatorForms HBMTranslatedNormIdeal HBMTranslatedIdealLines

private theorem residue_generated {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [Nontrivial R] [CharP R p] (u : 𝓞 K) (φ : 𝓞 K →+* R)
    (sur : Function.Surjective φ) (f : ZMod p →+* R)
    (hc : IsUnit (RingOfIntegers.exponent u:ZMod p)) (gen : ∃ t : ZMod p,φ u=f t) :
    Function.Surjective f := by
  let D := RingOfIntegers.exponent u
  have conductor_mem : (D:𝓞 K)∈conductor ℤ u := by
    have h : (D:ℤ)∈Ideal.under ℤ (conductor ℤ u) := by
      rw [←Int.ideal_span_absNorm_eq_self (Ideal.under ℤ (conductor ℤ u))]
      exact Ideal.mem_span_singleton_self _
    change algebraMap ℤ (𝓞 K) (D:ℤ)∈conductor ℤ u at h
    simpa only [map_natCast] using h
  have inside (v : 𝓞 K) (hv : v∈Algebra.adjoin ℤ {u}) : ∃ t : ZMod p,φ v=f t := by
    induction hv using Algebra.adjoin_induction with
    | mem z hz => simpa [Set.mem_singleton_iff.1 hz] using gen
    | algebraMap z => exact ⟨(z:ZMod p),by simp [algebraMap_int_eq]⟩
    | add x y _ _ hx hy =>
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      exact ⟨i+j,by simp only [map_add,hi,hj]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      exact ⟨i*j,by simp only [map_mul,hi,hj]⟩
  intro t
  obtain ⟨v,rfl⟩ := sur t
  obtain ⟨k,eq⟩ := inside ((D:𝓞 K)*v) ((mem_conductor_iff.1 conductor_mem) v)
  simp only [map_mul,map_natCast] at eq
  refine ⟨(↑(hc.unit⁻¹):ZMod p)*k,?_⟩
  apply (hc.map f).mul_right_inj.1
  rw [←map_mul,←mul_assoc,show (D:ZMod p)*(↑(hc.unit⁻¹):ZMod p)=1 from
    (congrArg (fun z : ZMod p => z*(↑(hc.unit⁻¹):ZMod p)) hc.unit_spec).symm.trans (by rw [←Units.val_mul,mul_inv_cancel];rfl),one_mul,map_natCast,eq]

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K
local notation "U" => gen a b c d

/-- Every proper ideal containing a good rational prime p and a primitive
lattice element has norm exactly p. Primality of the input ideal is not an
extra assumption. -/
theorem degree_one {p : ℕ} (pp : p.Prime) (ha : IsUnit (a:ZMod p))
    (hc : IsUnit (RingOfIntegers.exponent U:ZMod p)) (P : Ideal O) (proper : P≠⊤)
    (pv : (p:O)∈P) {x y : ℤ} (xy : x.natAbs.Coprime y.natAbs) (mem : (a:O)*x+U*y∈P) :
    P.absNorm=p ∧ IsUnit (y:ZMod p) := by
  let : Fact p.Prime := ⟨pp⟩
  let R := O ⧸ P
  let : Nontrivial R := Ideal.Quotient.nontrivial_iff.2 proper
  let φ := Ideal.Quotient.mk P
  have pz : (p:R)=0 := by simpa using (Ideal.Quotient.eq_zero_iff_mem.2 pv)
  let : CharP R p := (CharP.charP_iff_prime_eq_zero pp).2 pz
  let f : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  have e := Ideal.Quotient.eq_zero_iff_mem.2 mem
  change φ ((a:O)*x+U*y)=0 at e
  simp only [map_add,map_mul,map_intCast] at e
  have unit : IsUnit (y:ZMod p) := by
    by_contra non
    have yz : (y:ZMod p)=0 := by_contra fun h => non (isUnit_iff_ne_zero.2 h)
    have yz' : (y:R)=0 := by simpa using congrArg f yz
    rw [yz',mul_zero,add_zero] at e
    have xz : (a:ZMod p)*(x:ZMod p)=0 := f.injective (by simpa using e)
    have xd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ((mul_eq_zero.1 xz).resolve_left ha.ne_zero)
    have yd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 yz
    apply pp.not_dvd_one
    rw [←xy.gcd_eq_one]
    exact Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.2 xd) (by simpa using Int.natAbs_dvd_natAbs.2 yd)
  have gen0 : ∃ t : ZMod p,φ U=f t := by
    let t := -(a:ZMod p)*(x:ZMod p)/(y:ZMod p)
    refine ⟨t,(unit.map f).mul_right_inj.1 ?_⟩
    rw [←map_mul,show (y:ZMod p)*t= -(a:ZMod p)*(x:ZMod p) from by dsimp [t];field_simp [unit.ne_zero],map_mul,map_neg,map_intCast,map_intCast,map_intCast]
    linear_combination e
  have bij := Equiv.ofBijective f ⟨f.injective,residue_generated U φ Ideal.Quotient.mk_surjective f hc gen0⟩
  refine ⟨?_,unit⟩
  change Nat.card R=p
  rw [←Nat.card_congr bij,Nat.card_zmod]

/-- In particular there cannot be two distinct proper ideals over p
dividing the same primitive lattice element at a good prime. -/
theorem unique {p : ℕ} (pp : p.Prime) (ha : IsUnit (a:ZMod p)) (hc : IsUnit (RingOfIntegers.exponent U:ZMod p))
    {P Q : Ideal O} (p0 : P≠⊤) (q0 : Q≠⊤) (p1 : (p:O)∈P) (q1 : (p:O)∈Q)
    {x y : ℤ} (xy : x.natAbs.Coprime y.natAbs) (pl : (a:O)*x+U*y∈P) (ql : (a:O)*x+U*y∈Q) : P=Q := by
  obtain ⟨sz,unit⟩ := degree_one a b c d pp ha hc P p0 p1 xy pl
  obtain ⟨sz',_⟩ := degree_one a b c d pp ha hc Q q0 q1 xy ql
  apply slope_injective a b c d sz sz' pp.squarefree ha hc
  apply unit.mul_left_inj.1
  exact ((on_line a b c d P sz pp.squarefree ha x y).1 pl).symm.trans ((on_line a b c d Q sz' pp.squarefree ha x y).1 ql)
#print axioms degree_one
#print axioms unique
end ThreeCubesResearch.HBMTranslatedPrimitivePrime
