import FixedPrimeForm
import CubicResidueLifts
import Mathlib.Data.Nat.Factorization.Induction

/-! Local unit values of a binary cubic at the primes dividing a modulus
can be lifted by scalar multiplication and joined by the Chinese
remainder theorem on the two parameter coordinates. -/
namespace ThreeCubesResearch.CubicValueCRT
open CubicPath PrimeDenominatorForms

def value (f : Point ℤ) := form (f 0) (f 1) (f 2) (f 3)
def Represents (f : Point ℤ) (r : ℤ) (M : ℕ) : Prop := ∃ x y : ℤ, (M:ℤ) ∣ r-value f x y

theorem transfer_coprime {m r t : ℤ} (h : IsCoprime m r) (e : m∣r-t) : IsCoprime m t := by
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨k,hk⟩ := e
  exact ⟨a+b*k,b,by linear_combination hab-b*hk⟩

/-- For primes congruent to two modulo three, coprime endpoint
coefficients alone give every nonzero residue. -/
theorem inert {f : Point ℤ} (hc : IsCoprime (f 0) (f 3)) {p : ℕ} (hp : p.Prime)
    (hmod : p%3=2) {r : ℤ} (hr : IsCoprime (p:ℤ) r) : Represents f r p := by
  let : Fact p.Prime := ⟨hp⟩
  have hφ : p.totient.Coprime 3 := by
    rw [Nat.totient_prime hp,Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  obtain ⟨z,hz⟩ := (ZMod.coe_int_isUnit_iff_isCoprime r p).2 hr
  obtain ⟨x,y,hxy⟩ := PrimeDenominatorClasses.realize_unit (b:=f 1) (c:=f 2) hc p hp.ne_zero hφ z
  refine ⟨x,y,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  rw [Int.cast_sub,sub_eq_zero]
  exact hz.symm.trans hxy.symm

private theorem homogeneous (f : Point ℤ) (x y k : ℤ) :
    value f (k*x) (k*y) = value f x y*k^3 := by unfold value form; ring

theorem lift {f : Point ℤ} {r : ℤ} (p e : ℕ) (hp : p.Prime) (hr : IsCoprime (p:ℤ) r)
    (h : Represents f r (if p=3 then 9 else p)) : Represents f r (p^e) := by
  by_cases h3 : p=3
  · subst p
    obtain ⟨x,y,hd⟩ := h
    change (9:ℤ)∣r-value f x y at hd
    have hf := transfer_coprime hr ((show (3:ℤ)∣9 by decide).trans hd)
    obtain ⟨k,_,hk⟩ := CubicResidueLifts.at_three hf hd e
    exact ⟨k*x,k*y,by rw [homogeneous,Nat.cast_pow,Nat.cast_ofNat];
                         exact (pow_dvd_pow _ (by omega : e≤e+2)).trans hk⟩
  · obtain ⟨x,y,hd⟩ := h
    rw [if_neg h3] at hd
    obtain ⟨k,_,hk⟩ := CubicResidueLifts.away_three hp h3 (transfer_coprime hr hd) hd e
    exact ⟨k*x,k*y,by rw [homogeneous,Nat.cast_pow];
                         exact (pow_dvd_pow _ (by omega : e≤e+1)).trans hk⟩

private theorem combine_int {a b : ℤ} (hab : IsCoprime a b) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD a] ∧ z ≡ y [ZMOD b] := by
  obtain ⟨s,t,h⟩ := hab
  exact ⟨x+s*a*(y-x), Int.modEq_iff_dvd.2 ⟨-s*(y-x),by ring⟩,
    Int.modEq_iff_dvd.2 ⟨t*(y-x),by linear_combination -(y-x)*h⟩⟩

theorem respects (f : Point ℤ) {m x y u v : ℤ}
    (hx : x ≡ u [ZMOD m]) (hy : y ≡ v [ZMOD m]) :
    value f x y ≡ value f u v [ZMOD m] :=
  ((((hx.pow 3).mul_left _).add (((hx.pow 2).mul_left _).mul hy)).add
    ((hx.mul_left _).mul (hy.pow 2))).add ((hy.pow 3).mul_left _)

theorem combine {f : Point ℤ} {r : ℤ} {a b : ℕ} (hab : a.Coprime b)
    (ha : Represents f r a) (hb : Represents f r b) : Represents f r (a*b) := by
  obtain ⟨x,y,hxy⟩ := ha
  obtain ⟨u,v,huv⟩ := hb
  have cop : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using hab)
  obtain ⟨X,hx,hu⟩ := combine_int cop x u
  obtain ⟨Y,hy,hv⟩ := combine_int cop y v
  refine ⟨X,Y,?_⟩
  rw [Nat.cast_mul]
  exact cop.mul_dvd
    (Int.modEq_iff_dvd.1 ((respects f hx hy).trans (Int.modEq_iff_dvd.2 hxy)))
    (Int.modEq_iff_dvd.1 ((respects f hu hv).trans (Int.modEq_iff_dvd.2 huv)))

theorem of_local {f : Point ℤ} {r : ℤ} {M : ℕ} (hm : M≠0) (hr : IsCoprime (M:ℤ) r)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → Represents f r (if p=3 then 9 else p)) :
    Represents f r M := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,one_dvd _⟩
  | prime_pow p e hp he =>
    have hd : p∣p^e := dvd_pow_self _ he.ne'
    apply lift p e hp _ (h p hp hd)
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.cast_mul] at hr
    exact hr.of_mul_left_left
  | coprime a b ha hb hab ihA ihB =>
    rw [Nat.cast_mul] at hr
    exact combine hab
      (ihA (by omega) hr.of_mul_left_left (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b)))
      (ihB (by omega) hr.of_mul_left_right (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a)))

/-- The modulus is arbitrary. Only the local representability assumption
depends on the choice of the fixed form and the residue. -/
theorem in_progression (pv : PrimeDenominatorClasses.TranslatedPrimeValues)
    {n : ℤ} {f : Point ℤ} (hc : FixedPrimeForm.Certified n f)
    {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → Represents f r (if p=3 then 9 else p)) (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧ SumOfThreeCubes.IsSumOfThreeCubes ((p:ℤ)^3*n) := by
  obtain ⟨u,v,hd⟩ := of_local hm hr h
  obtain ⟨ha,hcop,hirr,hrepr⟩ := hc
  obtain ⟨p,x,y,hp,hl,hclass,he⟩ := PrimeDenominatorClasses.prime_at_residue pv ha hcop hirr
    M hm u v (transfer_coprime hr hd) L
  have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 hd
  push_cast at eqn
  exact ⟨p,hp,hl,hclass.trans (sub_eq_zero.1 eqn).symm,he ▸ hrepr x y⟩

end ThreeCubesResearch.CubicValueCRT
