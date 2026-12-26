import Dec26Image63Mark
import Dec26Image63Split

/-! Localizations of an active Jacobi factor. At a split denominator prime q
we use a nonzero component of the primitive Eisenstein factor. If q divides
the sum of numerators, no hypothesis on p modulo q is needed. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm CubicJacobi CubicFrobenius
open EisensteinResidual QuadraticAlgebra

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {C B : Eis} {t : ℤ} {χ : MulChar (ZMod p) Eis}

omit hp in
private theorem norm_trace_inert (h : Mark p t C) (iq : q%3=2) (ht : (q:ℤ)∣t) :
    ¬(q:ℤ)∣C.norm ∧ (q:ℤ)∣(C*C).im := by
  have pr := Nat.prime_iff_prime_int.mp hq.out
  obtain ⟨_,co,_,_,u,w,hn,hd⟩ := h
  have nn : ¬(q:ℤ)∣C.norm := by
    rw [norm_formula]
    exact pr.coprime_iff_not_dvd.mp (inert_coprime hq.out iq co)
  have nw : ¬(q:ℤ)∣w :=
    fun h => nn (by rw [hn]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have n3 : ¬(q:ℤ)∣3 := by
    intro h
    have d : q∣3 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three).mp d
    omega
  refine ⟨nn,?_⟩
  rw [show (C*C).im=(2*C.re-C.im)*C.im by rw [im_mul];ring]
  rcases hd with ⟨et,e⟩|⟨et,e⟩
  · have du := (pr.dvd_or_dvd (et ▸ ht : (q:ℤ)∣u*w)).resolve_right nw
    rw [e];exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_pow du (by decide))) _
  · have du := ((pr.dvd_or_dvd (et ▸ ht : (q:ℤ)∣3*(u*w))).resolve_left n3)
    rw [e];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_pow ((pr.dvd_or_dvd du).resolve_right nw) (by decide)) _) _

theorem inert_mark (ho : orderOf χ=3) (ne : p≠q) (iq : q%3=2)
    (h : Mark p t C) (ht : (q:ℤ)∣t)
    (e : C=jacobiSum χ χ * B^3 ∨ C=star (jacobiSum χ χ)*B^3) :
    χ q=1 := by
  have I : InertSymbol.Inert q := ⟨hq.out,iq⟩
  obtain ⟨nn,im⟩ := norm_trace_inert h iq ht
  have nb : ¬(q:ℤ)∣(B^3).norm := by
    intro dv
    apply nn
    rcases e with e|e <;> rw [e,map_mul] <;> exact dvd_mul_of_dvd_right dv _
  have H : InertSymbol.Symbol q (jacobiSum χ χ) (χ q) :=
    ⟨char_cube ho (separated ne),fun f => reciprocity ne iq f ho⟩
  have HB := InertSymbol.cube I nb
  rcases e with e|e
  · have E := InertSymbol.mul H HB
    rw [←e,mul_one] at E
    exact InertSymbol.trivial I nn im E
  · have E := InertSymbol.mul (InertSymbol.conj H) HB
    rw [←e,mul_one] at E
    simpa using congrArg star (InertSymbol.trivial I nn im E)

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
theorem split_cube (sq : q%3=1) (h : Mark p t C) (ht : (q:ℤ)∣t)
    (cond : (q:ℤ)∣C.norm → ∃ a : ZMod q, a^3=p)
    (f : Eis →+* ZMod q) (nz : f C ≠ 0) :
    ∃ x : ZMod q, x^3=p*f C := by
  obtain ⟨_,_,_,_,u,w,hn,hd⟩ := h
  have hpw : f C*f (star C)=p*(w:ZMod q)^3 := by
    rw [←map_mul,←algebraMap_norm_eq_mul_star,hn]
    simp
  have hw0 : (w:ZMod q)=0 → f (star C)=0 ∧ ∃ a : ZMod q, a^3=p := by
    intro e
    have dw := (ZMod.intCast_zmod_eq_zero_iff_dvd w q).mp e
    rw [e,zero_pow (by decide : (3:ℕ)≠0),mul_zero] at hpw
    exact ⟨(mul_eq_zero.mp hpw).resolve_left nz,cond
      (by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow dw (by decide)) _)⟩
  have hq3 : (3:ZMod q)≠0 := by exact_mod_cast (show ((3:ℕ):ZMod q) ≠ 0 by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three];omega)
  have eq : (t:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr ht
  rcases hd with ⟨et,e⟩|⟨et,e⟩
  · have rel : C+star C=(-((u:Eis)^3)) := by
      have h : C+star C=((2*C.re-C.im:ℤ):Eis) := by ext <;> simp; ring
      rw [h,e];push_cast;ring
    have r := congrArg f rel
    rw [map_add,map_neg,map_pow,map_intCast] at r
    by_cases hw : (w:ZMod q)=0
    · obtain ⟨z,a,ha⟩ := hw0 hw
      rw [z,add_zero] at r
      exact ⟨-a*u,by rw [r,←ha];ring⟩
    rw [et,Int.cast_mul] at eq
    rw [(mul_eq_zero.mp eq).resolve_right hw,zero_pow (by decide : (3:ℕ)≠0),neg_zero] at r
    refine ⟨-(f C)/(w:ZMod q),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ hw)]
    linear_combination f C*hpw - (f C)^2*r
  · have rel : C-star C=(-delta*(u:Eis))^3 := by
      have h : C-star C=(C.im:Eis)*delta := by ext <;> simp [delta,root];ring
      have d : delta^3= -3*delta := by decide +kernel
      rw [h,e,mul_pow,(by decide : Odd 3).neg_pow,d]
      push_cast
      ring
    have r := congrArg f rel
    rw [map_sub,map_pow,map_mul,map_neg,map_intCast] at r
    by_cases hw : (w:ZMod q)=0
    · obtain ⟨z,a,ha⟩ := hw0 hw
      rw [z,sub_zero] at r
      exact ⟨a*(-f delta*u),by rw [r,←ha,mul_pow]⟩
    rw [et,Int.cast_mul,Int.cast_mul,Int.cast_ofNat] at eq
    have eu := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hq3)).resolve_right hw
    rw [eu,mul_zero,zero_pow (by decide : (3:ℕ)≠0)] at r
    refine ⟨f C/(w:ZMod q),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ hw)]
    linear_combination f C*hpw + (f C)^2*r

theorem split_mark (ho : orderOf χ=3) (ne : p≠q) (sq : q%3=1)
    (h : Mark p t C) (ht : (q:ℤ)∣t)
    (cond : (q:ℤ)∣C.norm → ∃ a : ZMod q, a^3=p)
    (e : C=jacobiSum χ χ*B^3 ∨ C=star (jacobiSum χ χ)*B^3) :
    χ q=1 := by
  obtain ⟨f,nz⟩ := split_nonzero sq h.1
  obtain ⟨x,hx⟩ := split_cube sq h ht cond f nz
  obtain ⟨g,hg⟩ : ∃ g : Eis →+* ZMod q, f C=g (jacobiSum χ χ)*(f B)^3 := by
    rcases e with e|e
    · exact ⟨f,by rw [e,map_mul,map_pow]⟩
    · exact ⟨f.comp (starRingEnd Eis),by rw [e,map_mul,map_pow];rfl⟩
  have nB : f B ≠ 0 := by intro he;apply nz;rw [hg,he,zero_pow (by decide : (3:ℕ)≠0),mul_zero]
  have nx : x≠0 := by
    intro he
    exact mul_ne_zero (separated ne.symm) nz (hx.symm.trans (by rw [he,zero_pow (by decide : (3:ℕ)≠0)]))
  have e3 : (x/f B)^3=p*g (jacobiSum χ χ) := by
    rw [div_pow,hx,hg,div_eq_iff (pow_ne_zero _ nB),mul_assoc]
  have ff := split_reciprocity ne sq g ho
  rw [←e3,←pow_mul,show 3*((q-1)/3)=q-1 by omega,
    ZMod.pow_card_sub_one_eq_one (div_ne_zero nx nB),mul_one] at ff
  exact split_faithful sq g (char_cube ho (separated ne)) ff

end ThreeCubesResearch.PrimeImage
