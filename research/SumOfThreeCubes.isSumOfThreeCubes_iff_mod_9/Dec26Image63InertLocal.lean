import Dec26Image63Inert

/-! Denominator restrictions at every inert prime level p ≡ 8 (mod 9).
An inert denominator prime is necessarily 8 modulo 9. At a split q
one has q ≡ 1 modulo 9 or p is a noncube modulo q. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicFrobenius

variable {q p : ℕ} [hq : Fact q.Prime] {B C : Eis} {t : ℤ}

theorem inert_inert (iq : q%3=2) (h : Twist p 1 t (B^3)) (ht : (q:ℤ)∣t) :
    q%9=8 := by
  have pr := Nat.prime_iff_prime_int.mp hq.out
  have I : InertSymbol.Inert q := ⟨hq.out,iq⟩
  obtain ⟨_,co,u,w,hn,hs,et⟩ := h
  have nn : ¬(q:ℤ)∣(B^3).norm := by
    rw [norm_formula]
    exact pr.coprime_iff_not_dvd.mp (inert_coprime hq.out iq co)
  have nw : ¬(q:ℤ)∣w :=
    fun h => nn (by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have du := (pr.dvd_or_dvd (et ▸ ht : (q:ℤ)∣u*w)).resolve_right nw
  have tr : (q:ℤ)∣(B^3).re+(B^3).im := by
    rw [hs];exact dvd_mul_of_dvd_right (dvd_pow du (by decide)) _
  have hv := InertSymbol.trivial I (by rw [norm_rotate];exact nn) (trace_real (B^3) q tr)
    (InertSymbol.mul (root_symbol q) (InertSymbol.cube I nn))
  rwa [mul_one,root_exponent iq] at hv

private theorem split_nonzero_inert (sq : q%3=1) (co : IsCoprime C (star C)) :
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

theorem inert_split (sq : q%3=1) (h : Twist p 1 t (B^3)) (ht : (q:ℤ)∣t)
    (cond : ∃ a : ZMod q, a^3=p) : q%9=1 := by
  obtain ⟨f,nz⟩ := split_nonzero_inert sq h.1
  obtain ⟨x,hx⟩ := twist_cube h ht (fun _ => by simpa using cond) f nz
  rw [Nat.cast_one,one_mul,map_mul,map_pow] at hx
  have nb : f B≠0 := by
    intro he;apply nz;rw [map_pow,he,zero_pow (by decide : (3:ℕ)≠0)]
  have nr : f root≠0 := by
    intro he
    have hh := congrArg f primitive_root.pow_eq_one
    simp [he] at hh
  have e : (x/f B)^3=f root := by
    rw [div_pow,hx,div_eq_iff (pow_ne_zero _ nb)]
  have nx : x/f B≠0 := fun he => nr (by rw [←e,he,zero_pow (by decide : (3:ℕ)≠0)])
  have hr : root^((q-1)/3)=1 := by
    apply split_faithful sq f
    · rw [←pow_mul,mul_comm,pow_mul,primitive_root.pow_eq_one,one_pow]
    rw [map_pow,←e,←pow_mul,show 3*((q-1)/3)=q-1 by omega,ZMod.pow_card_sub_one_eq_one nx]
  rw [primitive_root.pow_eq_one_iff_dvd] at hr
  have := hq.out.two_le
  omega

theorem inert_restrictions (hp : p.Prime) (sp : p%9=8) {x y : ℚ} (hm : MinimalPair p x y) :
    x.den=y.den ∧ ¬2∣x.den ∧ ¬3∣x.den ∧
    ∀ q : ℕ, q.Prime → q∣x.den → (q%3=2 ∨ ∃ a : ZMod q, a^3=p) →
      q%9=1 ∨ q%9=8 := by
  obtain ⟨eq,ht,he⟩ := clear hm
  have n3 : ¬3∣x.den := by exact_mod_cast inert_three hp (by omega) ht he
  obtain ⟨B,hB⟩ := inert_twisted hp sp ht he
  refine ⟨eq,?_,n3,?_⟩
  · intro hd
    have hh := inert_inert (q:=2) rfl hB (by exact_mod_cast hd)
    contradiction
  intro q hq d hc
  let : Fact q.Prime := ⟨hq⟩
  have dq : (q:ℤ)∣(x.den:ℤ) := by exact_mod_cast d
  by_cases iq : q%3=2
  · exact Or.inr (inert_inert iq hB dq)
  have sq : q%3=1 := by
    have nn : ¬3∣q := fun dv => n3 (dvd_trans dv d)
    omega
  exact Or.inl (inert_split sq hB dq (hc.resolve_left iq))

theorem inert_coordinate (hp : p.Prime) (sp : p%9=8)
    {n z : ℤ} (e : n-z^3=p ∨ n-z^3= -(p:ℤ))
    (sol : ∃ x y : ℚ, x^3+y^3=(p:ℚ)) :
    ∃ x y : ℚ, x^3+y^3+(z:ℚ)^3=n ∧ x.den=y.den ∧ ¬2∣x.den ∧ ¬3∣x.den ∧
      p^2≤4*x.den^3 ∧ ∀ q : ℕ, q.Prime → q∣x.den → (q%3=2 ∨ ∃ a : ZMod q, a^3=p) →
      q%9=1 ∨ q%9=8 := by
  obtain ⟨x,y,hm⟩ := minimal sol
  obtain ⟨eq,h2,h3,hq⟩ := inert_restrictions hp sp hm
  have lower := inert_lower hp sp hm.1
  rcases e with e|e
  · refine ⟨x,y,?_,eq,h2,h3,lower,hq⟩
    have he : (n:ℚ)-z^3=p := by exact_mod_cast e
    linear_combination hm.1-he
  · refine ⟨-x,-y,?_,by simpa using eq,by simpa using h2,by simpa using h3,
      by simpa using lower,by simpa using hq⟩
    have he : (n:ℚ)-z^3= -(p:ℚ) := by exact_mod_cast e
    linear_combination -hm.1-he

end ThreeCubesResearch.PrimeImage
