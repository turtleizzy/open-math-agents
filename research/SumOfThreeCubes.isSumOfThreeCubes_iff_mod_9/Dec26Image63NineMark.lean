import Dec26Image63NineClass

/-! The normalized primary factor on a least pair at 9p. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi RamifiedSymbol

variable {C : Eis} {p : ℕ} [hp : Fact p.Prime] {a b t : ℤ}

theorem nine_extract (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠3)
    (ht : Least (9*(p:ℤ)) t) (he : a^3+b^3=9*(p:ℤ)*t^3) :
    ∃ C : Eis, IsCoprime C (star C) ∧ IsCoprime C.re C.im ∧ ¬3∣C.norm ∧
      3∣C.im ∧ ¬3∣C.re-C.im ∧ IsCoprime C.norm (C.re-C.im) ∧
      C.norm*(C.re-C.im)=(p:ℤ)*t^3 := by
  have pr := Nat.prime_iff_prime_int.mp hp.out
  have hab := primitive_nine pr (by omega) ht he
  obtain ⟨s,hs,cs,hn,cp,eq⟩ := three_of_nine hab he
  have dt := nine_three sp nc ht he
  have ns : ¬3∣s := by
    intro ds
    have h : 3∣(p:ℤ)*t^3 := eq ▸ dvd_mul_of_dvd_right ds _
    exact dt (Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_left (by omega)))
  have na : ¬3∣a := fun h =>
    Int.prime_three.not_isUnit (hab.isUnit_of_dvd' h (by omega))
  obtain ⟨r,hr,er,cr⟩ : ∃ r : ℤ, 3∣s-r ∧ Q (r-s) s=Q (a-s) s ∧ IsCoprime (r-s) s := by
    by_cases h : 3∣s-a
    · exact ⟨a,h,rfl,cs⟩
    have hs' : 3∣s-b := by
      have : s%3=1 ∨ s%3=2 := by omega
      have : a%3=1 ∨ a%3=2 := by omega
      omega
    have cb : IsCoprime (b-s) s := by
      obtain ⟨i,j,h⟩ := cs
      exact ⟨-i,i+j,by linear_combination h-i*hs⟩
    exact ⟨b,hs',by rw [show b=3*s-a by omega];unfold Q;ring,cb⟩
  let C : Eis := ⟨2*s-r,s-r⟩
  have e : C.norm=Q (a-s) s := by
    rw [norm_formula,←er]
    dsimp [C,Q]
    ring
  have ec : C.re-C.im=s := by dsimp [C];omega
  have h3 : ¬3∣C.norm := by rw [e];exact hn
  have cc : IsCoprime C.re C.im := by
    obtain ⟨i,j,h⟩ := cr
    exact ⟨j,-i-j,by dsimp [C];linear_combination h⟩
  exact ⟨C,conjugates_coprime cc (Int.prime_three.coprime_iff_not_dvd.mpr
      (by rw [norm_formula] at h3;exact h3)),
    cc,h3,hr,by rw [ec];exact ns,by rw [e,ec];exact cp,by rw [e,ec];exact eq⟩

def NineMark (k l : ℕ) (t : ℤ) (C : Eis) : Prop :=
  IsCoprime C (star C) ∧ IsCoprime C.re C.im ∧
  ∃ u w : ℤ, C.norm=(k:ℤ)*w^3 ∧ C.re-C.im=(l:ℤ)*u^3 ∧ t=u*w

theorem nine_mark (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠3)
    (ht : Least (9*(p:ℤ)) t) (he : a^3+b^3=9*(p:ℤ)*t^3) :
    ∃ C B : Eis,
      (p%9=1 ∧ NineMark 1 p t C ∧ C=B^3) ∨
      (NineMark p 1 t C ∧ ∃ χ : MulChar (ZMod p) Eis, orderOf χ=3 ∧
        χ 3=root^((p-1)/3) ∧ C=jacobiSum χ χ*B^3) := by
  have pr := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨C,co,cc,hn,hi,ns,cp,eq⟩ := nine_extract sp nc ht he
  by_cases hc : IsCoprime (p:ℤ) C.norm
  · have ds := hc.dvd_of_dvd_mul_left (show (p:ℤ)∣C.norm*(C.re-C.im) from ⟨_,eq⟩)
    obtain ⟨w,v,u,hw,hv,hu,et⟩ := three_factors pr.ne_zero
      isCoprime_one_right cp isCoprime_one_left ds
      (show C.norm*1*(C.re-C.im)=(p:ℤ)*t^3 by rw [mul_one,eq])
    obtain ⟨B,hB⟩ := pure_cube co hn hi hw
    have hv1 : v=1 := (show Odd 3 by decide).pow_injective
      (by change v^3=(1:ℤ)^3;rw [←hv,one_pow])
    have h : Ramified C 1 := by
      rw [hB]
      apply ramified_cube <;> rw [←hB]
      · exact co
      · exact hn
    have nu : ¬3∣u := fun d => ns (by rw [hu];exact dvd_mul_of_dvd_right (dvd_pow d (by decide)) _)
    exact ⟨C,B,Or.inl ⟨inactive_one sp hn h hw hu nu,
      ⟨co,cc,u,w,by simpa using hw,hu,by rw [et,hv1,mul_one,mul_comm]⟩,hB⟩⟩
  obtain ⟨u,w,hu,hw,et⟩ := divide_unmarked pr hc cp eq
  have dv : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  obtain ⟨B,hB⟩ := factor_unmarked pr co hn hi hw
    (norm_sum ho) (im_three (ho ▸ pow_orderOf_eq_one χ) dv)
  obtain ⟨ψ,hψ,hE⟩ : ∃ ψ : MulChar (ZMod p) Eis, orderOf ψ=3 ∧ C=jacobiSum ψ ψ*B^3 := by
    rcases hB with h|h
    · exact ⟨χ,ho,h⟩
    · exact ⟨χ⁻¹,by rw [orderOf_inv,ho],by rw [CubicJacobi.inverse,jacobiSum_ringHomComp];exact h⟩
  have nu : ¬3∣u := fun d => ns (by rw [hu];exact dvd_pow d (by decide))
  exact ⟨C,B,Or.inr ⟨⟨co,cc,u,w,hw,by simpa using hu,et⟩,ψ,hψ,
    active_value sp hn (ramified_image sp hψ co hn hE) hw hu nu,hE⟩⟩

end ThreeCubesResearch.PrimeImage
