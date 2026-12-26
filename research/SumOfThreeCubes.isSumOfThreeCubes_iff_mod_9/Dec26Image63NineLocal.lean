import Dec26Image63NineMark
import Dec26Image63TwoPrime

/-! A uniform symbol equation at every pole of a least pair on level 9p. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius

variable {k l q : ℕ} [hq : Fact q.Prime] {C B A J : Eis} {t : ℤ}

theorem inert_nine (iq : q%3=2) (h : NineMark k l t C) (ht : (q:ℤ)∣t)
    (e : C=J*B^3) (hh : InertSymbol.Symbol q J A) :
    root^exponent q * A=1 := by
  have pr := Nat.prime_iff_prime_int.mp hq.out
  have I : InertSymbol.Inert q := ⟨hq.out,iq⟩
  obtain ⟨_,co,u,w,hn,hs,et⟩ := h
  have nn : ¬(q:ℤ)∣C.norm := by
    rw [norm_formula]
    exact pr.coprime_iff_not_dvd.mp (inert_coprime hq.out iq co)
  have nw : ¬(q:ℤ)∣w :=
    fun h => nn (by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have du := (pr.dvd_or_dvd (et ▸ ht : (q:ℤ)∣u*w)).resolve_right nw
  have tr : (q:ℤ)∣(root*C).im := by
    rw [show (root*C).im=C.re-C.im by simp [root];ring,hs]
    exact dvd_mul_of_dvd_right (dvd_pow du (by decide)) _
  have nb : ¬(q:ℤ)∣(B^3).norm :=
    fun d => nn (by rw [e,map_mul];exact dvd_mul_of_dvd_right d _)
  have HH := InertSymbol.mul hh (InertSymbol.cube I nb)
  rw [←e,mul_one] at HH
  exact InertSymbol.unique I (InertSymbol.mul (root_symbol q) HH)
    (InertSymbol.real I (by rw [norm_rotate];exact nn) tr)

private theorem split_nonzero_nine (sq : q%3=1) (co : IsCoprime C (star C)) :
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

theorem nine_cube (h : NineMark k l t C) (ht : (q:ℤ)∣t)
    (cond : ∃ a : ZMod q, a^3=9*(k*l))
    (f : Eis →+* ZMod q) (nz : f C≠0) :
    ∃ x : ZMod q, x^3=k*f (root*C) := by
  obtain ⟨_,_,u,w,hn,hs,et⟩ := h
  let T := root*C
  have nt : f T≠0 := by
    have hr : f root≠0 := by
      intro h
      have hh := congrArg f primitive_root.pow_eq_one
      simp [h] at hh
    rw [show T=root*C from rfl,map_mul]
    exact mul_ne_zero hr nz
  have hpw : f T*f (star T)=k*(w:ZMod q)^3 := by
    rw [←map_mul,←algebraMap_norm_eq_mul_star,show T.norm=C.norm from norm_rotate C,hn]
    simp
  have rel : T-star T= (l:Eis)*(u:Eis)^3*delta := by
    have hh : T-star T=(T.im:Eis)*delta := by ext <;> simp [delta,root];ring
    rw [hh,show T.im=C.re-C.im by simp [T,root];ring,hs]
    push_cast
    rfl
  have r := congrArg f rel
  rw [map_sub,map_mul f _ delta,map_mul f (l:Eis),map_natCast,map_pow,map_intCast] at r
  by_cases hw : (w:ZMod q)=0
  · rw [hw,zero_pow (by decide : (3:ℕ)≠0),mul_zero] at hpw
    rw [(mul_eq_zero.mp hpw).resolve_left nt,sub_zero] at r
    obtain ⟨z,hz⟩ := cond
    have nd : f delta≠0 := by
      intro hd
      exact nt (by rw [r,hd,mul_zero])
    have h4 : (f delta)^4=9 := by
      rw [←map_pow,show delta^4=9 by decide +kernel,map_ofNat]
    refine ⟨z*u/f delta,?_⟩
    change _ = k*f T
    rw [r,div_pow,div_eq_iff (pow_ne_zero _ nd),mul_pow,hz]
    linear_combination -(k:ZMod q)*l*(u:ZMod q)^3*h4
  have eq : (t:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr ht
  rw [et,Int.cast_mul] at eq
  rw [(mul_eq_zero.mp eq).resolve_right hw,zero_pow (by decide : (3:ℕ)≠0),mul_zero,zero_mul] at r
  refine ⟨f T/(w:ZMod q),?_⟩
  change _ = k*f T
  rw [div_pow,div_eq_iff (pow_ne_zero _ hw)]
  linear_combination f T*hpw + (f T)^2*r

theorem split_nine (sq : q%3=1) (h : NineMark k l t C) (ht : (q:ℤ)∣t)
    (cond : ∃ a : ZMod q, a^3=9*(k*l)) (e : C=J*B^3) (ha : A^3=1)
    (hs : ∀ f : Eis →+* ZMod q, f A*((k:ZMod q)*f J)^((q-1)/3)=1) :
    root^exponent q * A=1 := by
  obtain ⟨f,nz⟩ := split_nonzero_nine sq h.1
  obtain ⟨x,hx⟩ := nine_cube h ht cond f nz
  have nB : f B ≠ 0 := by
    intro he;apply nz;rw [e,map_mul,map_pow,he,zero_pow (by decide : (3:ℕ)≠0),mul_zero]
  have nr : f root≠0 := by
    intro he
    have hh := congrArg f primitive_root.pow_eq_one
    simp [he] at hh
  have e3 : (x/f B)^3=f root*(k*f J) := by
    rw [div_pow,hx,e,map_mul,map_mul,map_pow,div_eq_iff (pow_ne_zero _ nB)]
    ring
  have ff := hs f
  have nx : x/f B≠0 := by
    intro z
    have h0 : (k:ZMod q)*f J=0 :=
      (mul_eq_zero.mp (e3.symm.trans (by rw [z,zero_pow (by decide : (3:ℕ)≠0)]))).resolve_left nr
    have ne : (q-1)/3 ≠ 0 := by have := hq.out.two_le;omega
    rw [h0,zero_pow ne,mul_zero] at ff
    exact zero_ne_one ff
  have hz : (f root)^((q-1)/3)*(k*f J)^((q-1)/3)=1 := by
    rw [←mul_pow,←e3,←pow_mul,show 3*((q-1)/3)=q-1 by omega,
      ZMod.pow_card_sub_one_eq_one nx]
  have hg := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one ff) (ff.trans hz.symm)
  apply split_faithful sq f
  · rw [mul_pow,(root_symbol q).1,ha,one_mul]
  · rw [map_mul,map_pow,hg,←pow_add,←map_pow,
      (primitive_root.pow_eq_one_iff_dvd _).mpr (split_div sq),map_one]

end ThreeCubesResearch.PrimeImage
