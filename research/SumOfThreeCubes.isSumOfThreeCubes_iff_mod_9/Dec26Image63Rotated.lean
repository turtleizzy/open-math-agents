import Dec26Image63Twist

/-! A single choice of character works at all primes q, split or inert.
For q dividing the denominator and ℓp cubic modulo q, it has a prescribed
value determined just by q modulo nine. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius

variable {ℓ p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {C B : Eis} {t : ℤ} {χ : MulChar (ZMod p) Eis}

theorem inert_twist (ho : orderOf χ=3) (ne : p≠q) (iq : q%3=2)
    (h : Twist ℓ p t C) (ht : (q:ℤ)∣t ∨ q=ℓ) (e : C=jacobiSum χ χ*B^3) :
    root^exponent q * χ q = 1 := by
  have pr := Nat.prime_iff_prime_int.mp hq.out
  have I : InertSymbol.Inert q := ⟨hq.out,iq⟩
  obtain ⟨_,co,u,w,hn,hs,et⟩ := h
  have nn : ¬(q:ℤ)∣C.norm := by
    rw [norm_formula]
    exact pr.coprime_iff_not_dvd.mp (inert_coprime hq.out iq co)
  have nw : ¬(q:ℤ)∣w :=
    fun h => nn (by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have tr : (q:ℤ)∣C.re+C.im := by
    rw [hs]
    rcases ht with d | rfl
    · have du := (pr.dvd_or_dvd (et ▸ d : (q:ℤ)∣u*w)).resolve_right nw
      exact dvd_mul_of_dvd_right (dvd_pow du (by decide)) _
    · exact dvd_mul_right _ _
  have nb : ¬(q:ℤ)∣(B^3).norm :=
    fun d => nn (by rw [e,map_mul];exact dvd_mul_of_dvd_right d _)
  have H : InertSymbol.Symbol q (jacobiSum χ χ) (χ q) :=
    ⟨char_cube ho (separated ne),fun f => reciprocity ne iq f ho⟩
  have HH := InertSymbol.mul H (InertSymbol.cube I nb)
  rw [←e,mul_one] at HH
  exact InertSymbol.trivial I (by rw [norm_rotate];exact nn) (trace_real C q tr)
    (InertSymbol.mul (root_symbol q) HH)

private theorem split_nonzero (sq : q%3=1) (co : IsCoprime C (star C)) :
    ∃ f : Eis →+* ZMod q, f C≠0 := by
  obtain ⟨f⟩ := split_reduction sq
  by_cases h : f C=0
  · refine ⟨f.comp (starRingEnd Eis),?_⟩
    change f (star C)≠0
    intro he
    obtain ⟨u,v,hc⟩ := co
    have hh := congrArg f hc
    simp [h,he] at hh
  · exact ⟨f,h⟩

omit hp in
theorem twist_cube (h : Twist ℓ p t C) (ht : (q:ℤ)∣t)
    (cond : (q:ℤ)∣C.norm → ∃ a : ZMod q, a^3=ℓ*p)
    (f : Eis →+* ZMod q) (nz : f C≠0) :
    ∃ x : ZMod q, x^3=p*f (root*C) := by
  obtain ⟨_,_,u,w,hn,hs,et⟩ := h
  let T := root*C
  have nt : f T≠0 := by
    have hr : f root≠0 := by
      intro h
      have hh := congrArg f primitive_root.pow_eq_one
      simp [h] at hh
    rw [show T=root*C from rfl,map_mul]
    exact mul_ne_zero hr nz
  have hpw : f T*f (star T)=p*(w:ZMod q)^3 := by
    rw [←map_mul,←algebraMap_norm_eq_mul_star,show T.norm=C.norm from norm_rotate C,hn]
    simp
  have rel : T+star T= -((ℓ:Eis)*(u:Eis)^3) := by
    have hh : T+star T=((2*T.re-T.im:ℤ):Eis) := by ext <;> simp;ring
    rw [hh,show 2*T.re-T.im= -(C.re+C.im) from trace_rotate C,hs]
    push_cast
    rfl
  have r := congrArg f rel
  rw [map_add,map_neg,map_mul f (ℓ:Eis),map_natCast,map_pow,map_intCast] at r
  by_cases hw : (w:ZMod q)=0
  · have dw := (ZMod.intCast_zmod_eq_zero_iff_dvd w q).mp hw
    rw [hw,zero_pow (by decide : (3:ℕ)≠0),mul_zero] at hpw
    rw [(mul_eq_zero.mp hpw).resolve_left nt,add_zero] at r
    obtain ⟨z,hz⟩ := cond (by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow dw (by decide)) _)
    refine ⟨-z*u,?_⟩
    change _ = p*f T
    rw [r]
    linear_combination -((u:ZMod q)^3)*hz
  have eq : (t:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr ht
  rw [et,Int.cast_mul] at eq
  rw [(mul_eq_zero.mp eq).resolve_right hw,zero_pow (by decide : (3:ℕ)≠0),mul_zero,neg_zero] at r
  refine ⟨-(f T)/(w:ZMod q),?_⟩
  change _ = p*f T
  rw [div_pow,div_eq_iff (pow_ne_zero _ hw)]
  linear_combination f T*hpw - (f T)^2*r

omit hq in
theorem split_div (sq : q%3=1) : 3∣exponent q+(q-1)/3 := by
  let k := (q-1)/3
  have h : q=3*k+1 := by unfold k;omega
  have hh : q^2=3*(k*(q+1))+1 := by rw [h];ring
  unfold exponent
  change 3∣(q^2-1)/3+k
  rw [hh,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<3)]
  exact ⟨k*(k+1),by rw [h];ring⟩

theorem split_twist (ho : orderOf χ=3) (ne : p≠q) (sq : q%3=1)
    (h : Twist ℓ p t C) (ht : (q:ℤ)∣t)
    (cond : (q:ℤ)∣C.norm → ∃ a : ZMod q, a^3=ℓ*p)
    (e : C=jacobiSum χ χ*B^3) :
    root^exponent q * χ q = 1 := by
  obtain ⟨f,nz⟩ := split_nonzero sq h.1
  obtain ⟨x,hx⟩ := twist_cube h ht cond f nz
  have nB : f B ≠ 0 := by
    intro he;apply nz;rw [e,map_mul,map_pow,he,zero_pow (by decide : (3:ℕ)≠0),mul_zero]
  have nr : f root≠0 := by
    intro he
    have hh := congrArg f primitive_root.pow_eq_one
    simp [he] at hh
  have nx : x≠0 := by
    intro he
    apply mul_ne_zero (separated ne.symm) (mul_ne_zero nr nz)
    rw [←map_mul,←hx,he,zero_pow (by decide : (3:ℕ)≠0)]
  have e3 : (x/f B)^3=f root*(p*f (jacobiSum χ χ)) := by
    rw [div_pow,hx,e,map_mul,map_mul,map_pow,div_eq_iff (pow_ne_zero _ nB)]
    ring
  have ff := split_reciprocity ne sq f ho
  have hz : (f root)^((q-1)/3)*(p*f (jacobiSum χ χ))^((q-1)/3)=1 := by
    rw [←mul_pow,←e3,←pow_mul,show 3*((q-1)/3)=q-1 by omega,
      ZMod.pow_card_sub_one_eq_one (div_ne_zero nx nB)]
  have hg := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one ff) (ff.trans hz.symm)
  apply split_faithful sq f
  · rw [mul_pow,(root_symbol q).1,char_cube ho (separated ne),one_mul]
  · rw [map_mul,map_pow,hg,←pow_add,←map_pow,
      (primitive_root.pow_eq_one_iff_dvd _).mpr (split_div sq),map_one]

end ThreeCubesResearch.PrimeImage
