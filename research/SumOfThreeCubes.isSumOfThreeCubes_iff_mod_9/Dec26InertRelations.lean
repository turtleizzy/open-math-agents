import Dec26SymbolCoordinates
import Dec26DyadicObstruction

/-! For a rational pair integral at two, the class of two cannot lie
in the span of the classes of the inert coefficient primes and the
inert denominator primes, tested at the split primes of the coefficient. -/
namespace ThreeCubesResearch.InertSymbol
open EisensteinResidual InertResidualFactors DyadicNorm NormAtTwo

def Persists (q : ℕ) (D : ℤ) : Prop := ∀ s d : ℤ, D=s^3*d → (q:ℤ)∣d

theorem persists_of_small {q : ℕ} (hq : q.Prime) {D : ℤ}
    (h : (q:ℤ)∣D) (h3 : ¬(q:ℤ)^3∣D) : Persists q D := by
  intro s d he
  have hs : ¬(q:ℤ)∣s := by
    intro hx
    apply h3
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 3) _
  rw [he] at h
  have qp := Nat.prime_iff_prime_int.mp hq
  exact (qp.dvd_or_dvd h).resolve_left (fun t => hs (qp.dvd_of_dvd_pow t))

variable {l : List ℕ} {D t : ℤ}

def Attached (l : List ℕ) (D t : ℤ) : Prop :=
  ∀ q∈l, Inert q ∧ ((q:ℤ)∣t ∨ Persists q D)

theorem factors (h : Attached l D t) : Factors l (D*t^3) := by
  intro q hq
  obtain ⟨iq,ht⟩ := h q hq
  refine ⟨iq,?_⟩
  rcases ht with ht|hd
  · exact dvd_mul_of_dvd_right (dvd_pow ht (by decide)) _
  · exact dvd_mul_of_dvd_left (hd 1 D (by ring)) _

theorem circle {a b D t : ℤ} (good : Cubic (2::l) D) (aux : Attached l D t)
    (hd : TwoClass D) (red : IsCoprime a t) (eq : a^3+b^3=D*t^3) : 2∣a+b := by
  by_cases hab : IsCoprime a b
  · exact InertSymbol.primitive good (factors aux) hd hab eq
  obtain ⟨p,hp,⟨x,hx⟩,⟨y,hy⟩⟩ := common_prime hab
  have hs : a+b=(p:ℤ)*(x+y) := by rw [hx,hy,mul_add]
  by_cases hz : x+y=0
  · rw [hs,hz,mul_zero]; exact dvd_zero _
  have small : (x+y).natAbs < (a+b).natAbs := by
    rw [hs,Int.natAbs_mul,Int.natAbs_natCast]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hz)
  have hpc := pow_ne_zero 3 (Nat.prime_iff_prime_int.mp hp).ne_zero
  have mult : (p:ℤ)^3*(x^3+y^3)=D*t^3 := by
    rw [hx,hy] at eq
    linear_combination eq
  have cop : IsCoprime ((p:ℤ)^3) (t^3) :=
    (red.of_isCoprime_of_dvd_left ⟨x,hx⟩).pow_left.pow_right
  obtain ⟨d,he⟩ := cop.dvd_of_dvd_mul_right ⟨x^3+y^3,mult.symm⟩
  have hg : Cubic (2::l) d := fun r hr hi dv =>
    good r hr hi (dvd_trans dv ⟨(p:ℤ)^3,by rw [he];ring⟩)
  have e' : x^3+y^3=d*t^3 := by
    apply mul_left_cancel₀ hpc
    rw [he] at mult
    linear_combination mult
  have hx' : IsCoprime x t := red.of_isCoprime_of_dvd_left ⟨p,by rw [hx];ring⟩
  have hq : Attached l d t := by
    intro r hr
    obtain ⟨ir,h⟩ := aux r hr
    refine ⟨ir,h.imp_right ?_⟩
    intro ht u w hw
    exact ht ((p:ℤ)*u) w (by rw [he,hw];ring)
  rw [hs]
  exact dvd_mul_of_dvd_right (circle hg hq (remove_cube hd he) hx' e') _
termination_by (a+b).natAbs
decreasing_by exact small

theorem relation {x y : ℚ} (hd : TwoClass D) (odd : ¬2∣D) (eq : x^3+y^3=D)
    (aux : Attached l D x.den) (good : Cubic (2::l) D) :
    2∣x.den ∧ 2∣y.den := by
  obtain ⟨he,clear⟩ := common_den eq
  have red : IsCoprime x.num (x.den:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa only [Int.gcd,Int.natAbs_natCast] using x.reduced.gcd_eq_one
  have h : (2:ℤ)∣D*(x.den:ℤ)^3 := by
    rw [←clear,show x.num^3+y.num^3=(x.num+y.num)*(x.num^2-x.num*y.num+y.num^2) by ring]
    exact dvd_mul_of_dvd_left (circle good aux hd red clear) _
  have ht : 2∣x.den := by
    exact_mod_cast Int.prime_two.dvd_of_dvd_pow ((Int.prime_two.dvd_or_dvd h).resolve_left odd)
  exact ⟨ht,he ▸ ht⟩

theorem outside_span {x y : ℚ} (hd : TwoClass D) (odd : ¬2∣D) (eq : x^3+y^3=D)
    (unit : ¬2∣x.den) (aux : Attached l D x.den) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ)∣D ∧ ∀ u : ZMod p, u^3≠2*(l.prod:ZMod p) := by
  by_contra! h
  have good : Cubic (2::l) D := by
    intro p hp sp dv
    simpa only [List.prod_cons,Nat.cast_mul,Nat.cast_ofNat] using h p hp sp dv
  exact unit (relation hd odd eq aux good).1

end ThreeCubesResearch.InertSymbol
