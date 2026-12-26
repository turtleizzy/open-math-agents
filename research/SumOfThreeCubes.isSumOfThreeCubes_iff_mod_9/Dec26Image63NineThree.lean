import Dec26Image63Nine

/-! Three-integrality on x³+y³=9p when p is split and 3 is a noncube at p.
For a putative pole, divide the linear factor by a further three, returning
to the existing ramified descent at coefficient 9p. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors InertResidualDescent EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi

variable {p : ℕ} [hp : Fact p.Prime] {a b t : ℤ}

theorem three_of_nine {p a b t : ℤ} (hab : IsCoprime a b) (he : a^3+b^3=9*p*t^3) :
    ∃ s : ℤ, a+b=3*s ∧ IsCoprime (a-s) s ∧ ¬3∣Q (a-s) s ∧
      IsCoprime (Q (a-s) s) s ∧ Q (a-s) s*s=p*t^3 := by
  have hs : 3∣a+b := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    exact ⟨3*p*t^3+a*b*(a+b),by linear_combination he⟩
  obtain ⟨s,hs⟩ := hs
  have cs : IsCoprime a s := by
    obtain ⟨x,y,h⟩ := hab
    exact ⟨x-y,3*y,by linear_combination h-y*hs⟩
  have na : ¬3∣a := by
    intro h
    exact Int.prime_three.not_isUnit (hab.isUnit_of_dvd' h (by omega))
  have cm : IsCoprime (a-s) s := by
    obtain ⟨x,y,h⟩ := cs
    exact ⟨x,x+y,by linear_combination h⟩
  have hn : ¬3∣Q (a-s) s := by
    intro h
    have w : (3:ℤ)∣a^2 := by
      rw [show a^2=Q (a-s) s+3*(a*s-s^2) by unfold Q;ring]
      exact dvd_add h (dvd_mul_right _ _)
    exact na (Int.prime_three.dvd_of_dvd_pow w)
  have cp : IsCoprime (Q (a-s) s) s := by
    obtain ⟨x,y,h⟩ := cs.pow_left (m:=2)
    exact ⟨x,y+3*x*(a-s),by unfold Q;linear_combination h⟩
  refine ⟨s,hs,cm,hn,cp,?_⟩
  apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
  rw [show b=3*s-a by omega] at he
  unfold Q
  linear_combination he

theorem nine_active {s : ℤ}
    (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠3)
    (ht : Least (9*(p:ℤ)) t) (dt : 3∣t)
    (cs : IsCoprime (a-s) s) (hn : ¬3∣Q (a-s) s)
    (cp : IsCoprime (Q (a-s) s) s) (he : Q (a-s) s*s=(p:ℤ)*t^3) :
    (p:ℤ)∣Q (a-s) s ∧ 9∣s := by
  obtain ⟨u,hu⟩ := dt
  have c := Int.prime_three.coprime_iff_not_dvd.mpr hn
  have d : 9∣s :=
    (c.pow_left (m:=2)).dvd_of_dvd_mul_left
      (show (3:ℤ)^2∣Q (a-s) s*s from ⟨(p:ℤ)*3*u^3,by rw [hu] at he;linear_combination he⟩)
  obtain ⟨v,hv⟩ := (show 3∣s by omega)
  have eq : Q (a-s) s*v=9*(p:ℤ)*u^3 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    rw [hu] at he
    linear_combination he-Q (a-s) s*hv
  have pr := Nat.prime_iff_prime_int.mp hp.out
  have act := over_three_norm (mul_ne_zero (by decide : (9:ℤ)≠0) pr.ne_zero)
    (concentrate_nine hp.out sp nc) ht hu hv cs hn
    (cp.of_isCoprime_of_dvd_right ⟨3,by rw [hv,mul_comm]⟩) eq
  refine ⟨?_,d⟩
  by_contra bad
  exact act ((c.pow_left (m:=2)).mul_left (pr.coprime_iff_not_dvd.mpr bad))

theorem nine_three (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠3)
    (ht : Least (9*(p:ℤ)) t) (he : a^3+b^3=9*(p:ℤ)*t^3) :
    ¬3∣t := by
  have pr := Nat.prime_iff_prime_int.mp hp.out
  have hab := primitive_nine pr (by omega) ht he
  obtain ⟨s,_,cs,hn,cp,eq⟩ := three_of_nine hab he
  intro dt
  obtain ⟨dv,d⟩ := nine_active sp nc ht dt cs hn cp eq
  let C : Eis := ⟨a-s,s⟩
  have e : C.norm=Q (a-s) s := norm_formula C
  have co : IsCoprime C (star C) :=
    conjugates_coprime cs (Int.prime_three.coprime_iff_not_dvd.mpr hn)
  have h3 : 3∣C.im := by change 3∣s;omega
  have aux : ∀ B A : Eis, C=A*B → A.norm=(p:ℤ) → 3∣A.im → 9∣A.im := by
    intro B A h ha ih
    have H := quotient (L:=s) (d:=t) (A:=A) (B:=B) pr (by rw [←h];exact co)
      (by rw [←h,e];exact hn) (by rw [←h];exact h3) (by rw [←h,e];exact cp)
      (by rw [←h,e];exact eq) ha ih
    exact H.2 (by rw [←h];exact d)
  have df : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) df primitive_root
  have ha := norm_sum ho
  have ih := im_three (ho ▸ pow_orderOf_eq_one χ) df
  have h9 : 9∣(jacobiSum χ χ).im := by
    obtain ⟨B,h|h⟩ := factor_primary pr (jacobiSum χ χ) C ha (by rw [e];exact dv)
    · exact aux B _ h ha ih
    · simpa using aux B _ h (by simpa using ha) (by simpa using ih)
  have nz : (3:ZMod p)≠0 := by
    exact_mod_cast (show ((3:ℕ):ZMod p)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three];omega)
  obtain ⟨x,hx⟩ := (kernel_iff ho nz).mp ((supplement ho sp).mp h9)
  exact nc x hx

theorem nine_pair (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠3)
    {x y : ℚ} (hm : MinimalPair (9*p) x y) : ¬3∣x.den ∧ ¬3∣y.den := by
  obtain ⟨e,ht,he⟩ := clear hm
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht he
  have d : ¬3∣x.den := by exact_mod_cast nine_three sp nc ht he
  exact ⟨d,e ▸ d⟩

end ThreeCubesResearch.PrimeImage
