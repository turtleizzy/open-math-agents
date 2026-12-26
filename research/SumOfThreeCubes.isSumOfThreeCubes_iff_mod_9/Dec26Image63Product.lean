import Dec26Image63Concentration

/-! On a product of one inert and one split prime, cubic nonresiduosity
of the inert prime forces a least pair to be integral at three. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors InertResidualDescent EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius

variable {ℓ p : ℕ} [hl : Fact ℓ.Prime] [hp : Fact p.Prime]
variable {a b t : ℤ} {χ : MulChar (ZMod p) Eis}

theorem product_squarefree (ne : p≠ℓ) : Squarefree ((ℓ:ℤ)*p) := by
  have lp := Nat.prime_iff_prime_int.mp hl.out
  have pp := Nat.prime_iff_prime_int.mp hp.out
  have nd : ¬(ℓ:ℤ)∣(p:ℤ) := fun d => ne
    ((Nat.prime_dvd_prime_iff_eq hl.out hp.out).mp (by exact_mod_cast d)).symm
  exact squarefree_mul_iff.mpr ⟨lp.irreducible.isRelPrime_iff_not_dvd.mpr nd,lp.squarefree,pp.squarefree⟩

theorem product_primitive (ne : p≠ℓ) (ht : Least ((ℓ:ℤ)*p) t)
    (he : a^3+b^3=(ℓ:ℤ)*p*t^3) : IsCoprime a b :=
  primitive_squarefree (product_squarefree ne) ht he

theorem divide_product {N L : ℤ} (hlN : IsCoprime (ℓ:ℤ) N)
    (h : ¬IsCoprime ((ℓ:ℤ)*p) N) (cl : IsCoprime N L)
    (e : N*L=(ℓ:ℤ)*p*t^3) :
    ∃ u w : ℤ, L=(ℓ:ℤ)*u^3 ∧ N=(p:ℤ)*w^3 ∧ t=u*w := by
  have hn : ¬IsCoprime (p:ℤ) N := fun h' => h (hlN.mul_left h')
  obtain ⟨V,hV⟩ := hlN.dvd_of_dvd_mul_left
    (show (ℓ:ℤ)∣N*L from ⟨p*t^3,by linear_combination e⟩)
  have e' : N*V=(p:ℤ)*t^3 := by
    apply mul_left_cancel₀ (show (ℓ:ℤ)≠0 by exact_mod_cast hl.out.ne_zero)
    rw [hV] at e
    linear_combination e
  have cv := cl.of_isCoprime_of_dvd_right (show V∣L from ⟨ℓ,by rw [hV];ring⟩)
  obtain ⟨u,w,hu,hw,ht⟩ := divide_unmarked (Nat.prime_iff_prime_int.mp hp.out) hn cv e'
  exact ⟨u,w,by rw [hV,hu],hw,ht⟩

theorem inert_image {C B : Eis} {q : ℕ} [hq : Fact q.Prime]
    (ho : orderOf χ=3) (ne : p≠q) (iq : q%3=2)
    (nn : ¬(q:ℤ)∣C.norm)
    (e : C=jacobiSum χ χ*B^3 ∨ C=star (jacobiSum χ χ)*B^3) :
    InertSymbol.Symbol q C (χ q) ∨ InertSymbol.Symbol q C (star (χ q)) := by
  have I : InertSymbol.Inert q := ⟨hq.out,iq⟩
  have nb : ¬(q:ℤ)∣(B^3).norm := by
    intro dv
    apply nn
    rcases e with e|e <;> rw [e,map_mul] <;> exact dvd_mul_of_dvd_right dv _
  have H : InertSymbol.Symbol q (jacobiSum χ χ) (χ q) :=
    ⟨char_cube ho (separated ne),fun f => reciprocity ne iq f ho⟩
  have HB := InertSymbol.cube I nb
  rcases e with e|e
  · left
    simpa only [e,mul_one] using InertSymbol.mul H HB
  · right
    simpa only [e,mul_one] using InertSymbol.mul (InertSymbol.conj H) HB

theorem product_sum (il : ℓ%3=2) (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠ℓ)
    (ht : Least ((ℓ:ℤ)*p) t) (he : a^3+b^3=(ℓ:ℤ)*p*t^3) : ¬3∣a+b := by
  have ne : p≠ℓ := by omega
  have pr := Nat.prime_iff_prime_int.mp hp.out
  have lp := Nat.prime_iff_prime_int.mp hl.out
  have hk : ¬3∣(ℓ:ℤ)*p := by rw [Int.prime_three.dvd_mul];omega
  have nk := mul_ne_zero lp.ne_zero pr.ne_zero
  have hab := product_primitive ne ht he
  intro hs
  obtain ⟨s,d,v,hd,_,hv,cs,hn,cp,eq⟩ := over_three hk hab he hs
  have conc := concentrates_product hl.out hp.out ne nc
  have div := over_three_norm nk conc ht hd hv cs hn cp eq
  have lc := inert_coprime hl.out il cs
  obtain ⟨u,w,hu,hw,_⟩ := divide_product lc div cp eq
  let C : Eis := ⟨a-s,s⟩
  have e : C.norm=Q (a-s) s := norm_formula C
  have co : IsCoprime C (star C) :=
    conjugates_coprime cs (Int.prime_three.coprime_iff_not_dvd.mpr hn)
  have dv : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  obtain ⟨B,hB⟩ := factor_unmarked pr co (by rw [e];exact hn) ⟨v,hv⟩
    (e.trans hw) (norm_sum ho) (im_three (ho ▸ pow_orderOf_eq_one χ) dv)
  have nn : ¬(ℓ:ℤ)∣C.norm := by rw [e]; exact lp.coprime_iff_not_dvd.mp lc
  have real : (ℓ:ℤ)∣C.im := ⟨3*u^3,by change s=_;rw [hv,hu];ring⟩
  have I : InertSymbol.Inert ℓ := ⟨hl.out,il⟩
  have h := InertSymbol.real I nn real
  have χ1 : χ ℓ=1 := by
    rcases inert_image ho ne il nn hB with H|H
    · exact InertSymbol.unique I H h
    · simpa using congrArg star (InertSymbol.unique I H h)
  obtain ⟨x,hx⟩ := (kernel_iff ho (separated ne)).mp χ1
  exact nc x hx

theorem product_three (il : ℓ%3=2) (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠ℓ)
    (ht : Least ((ℓ:ℤ)*p) t) (he : a^3+b^3=(ℓ:ℤ)*p*t^3) : ¬3∣t := by
  intro h
  have dv : (3:ℤ)∣(a+b)^3 :=
    ⟨(ℓ:ℤ)*p*(t/3)*t^2+a*b*(a+b),by
      have he' : t=3*(t/3) := by omega
      linear_combination he + ((ℓ:ℤ)*p)*t^2*he'⟩
  exact product_sum il sp nc ht he (Int.prime_three.dvd_of_dvd_pow dv)

theorem product_den_three (il : ℓ%3=2) (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠ℓ)
    {x y : ℚ} (hm : MinimalPair (ℓ*p) x y) : ¬3∣x.den ∧ ¬3∣y.den := by
  obtain ⟨den,ht,he⟩ := clear hm
  rw [Nat.cast_mul] at ht he
  have n : ¬3∣x.den := by exact_mod_cast product_three il sp nc ht he
  exact ⟨n,den ▸ n⟩

end ThreeCubesResearch.PrimeImage
