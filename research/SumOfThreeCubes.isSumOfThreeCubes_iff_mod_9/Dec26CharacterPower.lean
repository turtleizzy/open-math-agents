import Dec26DirectReciprocity
import Dec26SixCongruence

/-! A test for the character at q by a power of the Eisenstein argument.
The exponent is (q-1)/3 at a split prime and (q+1)/3 at an inert prime. -/
namespace ThreeCubesResearch.CubicPower
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius
open PrimeImage CubicLocal

def exponentAt (q : ℕ) := if q%3=1 then (q-1)/3 else (q+1)/3

def orient (q : ℕ) (A : Eis) := if q%3=1 then A else star A

variable {q : ℕ} {A C : Eis}

lemma cube_one (h : Value q C A) : A^3=1 := by
  unfold Value at h
  split_ifs at h <;> exact h.1

lemma norm_root (ha : A^3=1) : A*star A=1 := by
  obtain ⟨i,hi,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one ha
  interval_cases i <;> decide +kernel

variable [hq : Fact q.Prime]

lemma inert_frobenius (iq : q%3=2) {F : Type} [Field F] [CharP F q]
    (f : Eis →+* F) (C : Eis) : (f C)^q=f (star C) := by
  have he : (f root)^q=f (star root) := by
    obtain ⟨i,hi⟩ : ∃ i, q=3*i+2 := ⟨q/3, by omega⟩
    have hu : (f root)^3=1 := by rw [←map_pow,primitive_root.pow_eq_one,map_one]
    rw [hi,pow_add,pow_mul,hu,one_pow,one_mul,←map_pow,
      show root^2=star root by decide +kernel]
  have eq : star C=(C.re:Eis)+(C.im:Eis)*star root := by ext <;> simp [root]
  rw [InertSymbol.image f C,←frobenius_def,map_add,map_mul,map_intCast,map_intCast,
    frobenius_def,he,eq,map_add,map_mul,map_intCast,map_intCast]

lemma split_power (sq : q%3=1) (hn : ¬(q:ℤ)∣C.norm)
    (h : SplitSymbol.Split q C A) (f : Eis →+* ZMod q) :
    f (C^((q-1)/3)) = f A * f (star (C^((q-1)/3))) := by
  have e := h.2 f
  have nc : (C.norm:ZMod q)=f C*f (star C) := by
    rw [←map_mul,←algebraMap_norm_eq_mul_star]
    simp
  have nf := InertSymbol.nonzero f hn
  rw [nc,show f C*f (star C)*f C=f (star C)*(f C)^2 by ring,
    mul_pow, ←pow_mul] at e
  rw [star_pow,map_pow,map_pow]
  apply mul_right_cancel₀ (pow_ne_zero (2*((q-1)/3)) nf)
  rw [← pow_add, show (q-1)/3+2*((q-1)/3)=q-1 by omega,
    ZMod.pow_card_sub_one_eq_one nf, mul_assoc, e]

lemma inert_power (iq : q%3=2) (h : InertSymbol.Symbol q C A)
    {F : Type} [Field F] [CharP F q] (f : Eis →+* F) :
    f (C^((q+1)/3)) = f (star A) * f (star (C^((q+1)/3))) := by
  have he : exponent q+(q+1)/3=q*((q+1)/3) := by
    rw [(exponents iq).2, ←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.out.pos]
  have hc : f A*(f C)^((q+1)/3)=(f (star C))^((q+1)/3) := by
    rw [←h.2 f,←pow_add,he,pow_mul,inert_frobenius iq]
  rw [star_pow,map_pow,map_pow,←hc,←mul_assoc,←map_mul,mul_comm (star A),
    norm_root h.1,map_one,one_mul]

/-- Both types of unramified rational primes use a single coefficient comparison. -/
theorem field_relation (ne : q≠3) (hn : ¬(q:ℤ)∣C.norm) (h : Value q C A) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F q) (f : Eis →+* F),
      f (C^(exponentAt q)) = f (orient q A) * f (star (C^(exponentAt q))) := by
  by_cases sq : q%3=1
  · obtain ⟨f⟩ := split_reduction sq
    have hs : SplitSymbol.Split q C A := by simpa [Value,ne,sq] using h
    refine ⟨ZMod q,inferInstance,inferInstance,f,?_⟩
    simpa only [exponentAt,orient,if_pos sq] using split_power sq hn hs f
  · have iq := (CubicLocal.inert hq.out ne sq).2
    obtain ⟨f⟩ := reduction iq
    have hi : InertSymbol.Symbol q C A := by simpa [Value,ne,sq] using h
    refine ⟨AlgebraicClosure (ZMod q),inferInstance,inferInstance,f,?_⟩
    simpa only [exponentAt,orient,if_neg sq] using inert_power iq hi f

#print axioms field_relation
end ThreeCubesResearch.CubicPower
