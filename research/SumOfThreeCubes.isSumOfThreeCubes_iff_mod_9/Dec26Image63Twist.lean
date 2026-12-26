import Dec26Image63Product

/-! The two-prime denominator restrictions use a primary factor C and its
rotation T = ω C whose trace records the sum of the numerators. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius

variable {ℓ p q : ℕ} [hl : Fact ℓ.Prime] [hp : Fact p.Prime]
variable {C B : Eis} {a b t : ℤ} {χ : MulChar (ZMod p) Eis}

theorem root_symbol (q : ℕ) : InertSymbol.Symbol q root (root^exponent q) := by
  refine ⟨by rw [←pow_mul,mul_comm,pow_mul,primitive_root.pow_eq_one,one_pow],?_⟩
  intros
  rw [map_pow]

theorem root_exponent (iq : q%3=2) : root^exponent q=1 ↔ q%9=8 := by
  rw [primitive_root.pow_eq_one_iff_dvd,(exponents iq).2,Nat.prime_three.dvd_mul]
  omega

theorem normal_single {k : ℤ} (hd : k%9=1 ∨ k%9=8) (hs : ¬3∣a+b)
    (eq : a^3+b^3=k*t^3) : 3∣a ∨ 3∣b := by
  have h := congrArg (fun n:ℤ => n%9) eq
  change (a^3+b^3)%9=(k*t^3)%9 at h
  rw [Int.add_emod,Int.mul_emod] at h
  have ha := cubic a
  have hb := cubic b
  rcases cubic t with h0|h0|h0 <;> rcases hd with h1|h1 <;>
    rw [h1,h0.2] at h <;> norm_num at h <;> omega

theorem trace_rotate (C : Eis) : 2*(root*C).re-(root*C).im= -(C.re+C.im) := by
  simp [root]
  ring

theorem norm_rotate (C : Eis) : (root*C).norm=C.norm := by
  rw [map_mul,show root.norm=1 by decide +kernel,one_mul]

theorem trace_real (C : Eis) (q : ℕ) (h : (q:ℤ)∣C.re+C.im) :
    (q:ℤ)∣(root*C*(root*C)).im := by
  rw [show (root*C*(root*C)).im=(2*(root*C).re-(root*C).im)*(root*C).im by
    rw [im_mul];ring,trace_rotate]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr h) _

omit hp in
theorem normal_active (il : ℓ%3=2) (al : ℓ%9≠8) (nz : (ℓ:ℤ)*p ≠ 0)
    (hab : IsCoprime a b) (hb : 3∣b) (hs : ¬3∣a+b)
    (he : a^3+b^3=(ℓ:ℤ)*p*t^3) : ¬IsCoprime ((ℓ:ℤ)*p) (Q a b) := by
  intro h
  obtain ⟨u,w,hu,hw,_⟩ := split_coprime_coefficient nz h hab hs he
  let C : Eis := ⟨a,b⟩
  have e : C.norm=Q a b := norm_formula C
  have n3 : ¬3∣Q a b := by
    intro h
    apply hs
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    rw [show (a+b)^2=Q a b+3*(a*b) by unfold Q;ring]
    exact dvd_add h (dvd_mul_right _ _)
  have co : IsCoprime C (star C) :=
    conjugates_coprime hab (Int.prime_three.coprime_iff_not_dvd.mpr n3)
  obtain ⟨B,hB⟩ := pure_cube co (by rw [e];exact n3) hb (e.trans hw)
  have nn : ¬(ℓ:ℤ)∣C.norm := by
    rw [e]
    exact (Nat.prime_iff_prime_int.mp hl.out).coprime_iff_not_dvd.mp
      (inert_coprime hl.out il hab)
  have I : InertSymbol.Inert ℓ := ⟨hl.out,il⟩
  have H : InertSymbol.Symbol ℓ C 1 := by rw [hB];exact InertSymbol.cube I (hB ▸ nn)
  have ht := trace_real C ℓ ⟨(p:ℤ)*u^3,by change a+b=_;linear_combination hu⟩
  have hz := InertSymbol.trivial I (by rw [norm_rotate];exact nn) ht
    (InertSymbol.mul (root_symbol ℓ) H)
  rw [mul_one,root_exponent il] at hz
  exact al hz

def Twist (ℓ p : ℕ) (t : ℤ) (C : Eis) : Prop :=
  IsCoprime C (star C) ∧ IsCoprime C.re C.im ∧
  ∃ u w : ℤ, C.norm=(p:ℤ)*w^3 ∧ C.re+C.im=(ℓ:ℤ)*u^3 ∧ t=u*w

theorem twist_exists (il : ℓ%3=2) (sp : p%3=1) (al : ℓ%9≠8)
    (hd : ((ℓ:ℤ)*p)%9=8) (nc : ∀ x : ZMod p, x^3≠ℓ)
    (ht : Least ((ℓ:ℤ)*p) t) (he : a^3+b^3=(ℓ:ℤ)*p*t^3) :
    ∃ (C B : Eis) (χ : MulChar (ZMod p) Eis),
      Twist ℓ p t C ∧ orderOf χ=3 ∧ C=jacobiSum χ χ*B^3 := by
  have pr := Nat.prime_iff_prime_int.mp hp.out
  have lp := Nat.prime_iff_prime_int.mp hl.out
  have hab := product_primitive (by omega : p≠ℓ) ht he
  have hs := product_sum il sp nc ht he
  have single := normal_single (Or.inr hd) hs he
  obtain ⟨a,b,hab,hs,he,hb⟩ : ∃ a b : ℤ, IsCoprime a b ∧ ¬3∣a+b ∧
      a^3+b^3=(ℓ:ℤ)*p*t^3 ∧ 3∣b := by
    rcases single with h|h
    · exact ⟨b,a,hab.symm,by rwa [add_comm],by rwa [add_comm],h⟩
    · exact ⟨a,b,hab,hs,he,h⟩
  have act := normal_active il al (mul_ne_zero lp.ne_zero pr.ne_zero) hab hb hs he
  obtain ⟨u,w,hu,hw,et⟩ := divide_product (inert_coprime hl.out il hab)
    act (sum_coprime hab hs).symm (show Q a b*(a+b)=(ℓ:ℤ)*p*t^3 by unfold Q;linear_combination he)
  let C : Eis := ⟨a,b⟩
  have e : C.norm=Q a b := norm_formula C
  have n3 : ¬3∣Q a b := by
    intro h
    apply hs
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    rw [show (a+b)^2=Q a b+3*(a*b) by unfold Q;ring]
    exact dvd_add h (dvd_mul_right _ _)
  have co : IsCoprime C (star C) :=
    conjugates_coprime hab (Int.prime_three.coprime_iff_not_dvd.mpr n3)
  have tw : Twist ℓ p t C := ⟨co,hab,u,w,e.trans hw,hu,et⟩
  have dv : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  obtain ⟨B,hB|hB⟩ := factor_unmarked pr co (by rw [e];exact n3) hb
    (e.trans hw) (norm_sum ho) (im_three (ho ▸ pow_orderOf_eq_one χ) dv)
  · exact ⟨C,B,χ,tw,ho,hB⟩
  · exact ⟨C,B,χ⁻¹,tw,by rw [orderOf_inv,ho],by
      rw [CubicJacobi.inverse,jacobiSum_ringHomComp];exact hB⟩

end ThreeCubesResearch.PrimeImage
