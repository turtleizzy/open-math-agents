import Dec26Image63TwoLocal

/-! A complete dyadic criterion for a rational point to be a local
tangent intersection on a Fermat cubic of level not divisible by eight. -/

namespace ThreeCubesResearch.StrictReview
open Polynomial LocalHalf

private theorem lift_quartic {r : ℤ} (hr : ¬2∣r) (b c k : ℤ) :
    ∃ u : ℤ_[2], (r:ℤ_[2])*u - 2*b*u^4 - 2*c*u^3 + k = 0 := by
  let f : ℤ[X] := C r*X - C (2*b)*X^4 - C (2*c)*X^3 + C k
  have h1 : (r:ZMod 2) = 1 := by
    have rn : (r:ZMod 2)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hr
    exact (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ rn
  have h2 : (2:ZMod 2)=0 := by decide
  have fv : ((f.eval k:ℤ):ZMod 2)=0 := by
    simp [f,h1,←two_mul,h2]
  have fd : ((f.derivative.eval k:ℤ):ZMod 2)≠0 := by
    simp [f,derivative_mul,h1,h2]
  obtain ⟨u,he,_⟩ := PairSumFibers.hensel_simple f k fv fd
  exact ⟨u,by simpa [f,map_ofNat] using he⟩

private theorem pole_half {D : ℤ} {x y : ℚ} (e : x^3+y^3=D)
    (hD : 4 ∣ D) (hd : 2 ∣ x.den) :
    Tangent (D:ℚ_[2]) (x:ℚ_[2]) (y:ℚ_[2]) := by
  have hr : ¬(2:ℤ)∣x.num := by
    intro d
    have hh := Int.natAbs_dvd_natAbs.mpr d
    exact Nat.prime_two.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hh hd)
  obtain ⟨m,rfl⟩ := hD
  obtain ⟨k,hk⟩ : (2:ℤ) ∣ (x.den:ℤ) := by exact_mod_cast hd
  obtain ⟨u,hu⟩ := lift_quartic hr (x.num*m) (4*k*m) k
  apply reciprocal (u:=(u:ℚ_[2])) (by exact_mod_cast e)
  · have eq : (x.num:ℤ_[2])*u*(2-(4*m)*u^3)=
        (x.den:ℤ_[2])*(2*(4*m)*u^3-1) := by
      have hd' : (x.den:ℤ_[2]) = 2*k := by exact_mod_cast hk
      rw [hd']
      push_cast at hu
      linear_combination 2*hu
    have eq' : (x.num:ℚ_[2])*u*(2-(4*m)*(u:ℚ_[2])^3)=
        (x.den:ℚ_[2])*(2*(4*m)*(u:ℚ_[2])^3-1) := by
      exact congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) eq
    have nd : (x.den:ℚ_[2])≠0 := by exact_mod_cast x.den_ne_zero
    have hn : (x:ℚ_[2])*x.den=x.num := by exact_mod_cast Rat.mul_den_eq_num x
    push_cast
    apply mul_left_cancel₀ nd
    linear_combination eq' + (u:ℚ_[2])*(2-4*m*(u:ℚ_[2])^3)*hn
  · have hn : 1+((4*m:ℤ):ℤ_[2])*u^3≠0 := by
      intro h
      have hh := congrArg PadicInt.toZMod h
      simp [map_ofNat,show (4:ZMod 2)=0 by decide] at hh
    exact fun h => hn (Subtype.ext h)

private theorem direct {F : Type*} [Field F] [CharZero F] {D x y a : F}
    (e : x^3+y^3=D) (h : x*(2*a^3-D)=a*(2*D-a^3))
    (hn : D+a^3 ≠ 0) (hd : 2*a^3-D ≠ 0) :
    Tangent D x y := by
  let b := -y*(2*a^3-D)/(D+a^3)
  have hb : b^3 = D-a^3 := by
    unfold b
    rw [div_pow,div_eq_iff (pow_ne_zero _ hn)]
    linear_combination -(2*a^3-D)^3*e + congrArg (fun z : F => z^3) h
  refine ⟨a,b,by rw [hb]; ring,?_,?_,?_⟩
  · rw [hb]
    intro ha
    exact hd (by linear_combination ha)
  · rw [hb]
    linear_combination h
  · rw [hb]
    have he : b*(D+a^3) = -y*(2*a^3-D) := div_mul_cancel₀ _ hn
    linear_combination he

private theorem small_half {D : ℤ} {x y : ℚ} (e : x^3+y^3=D)
    (hD : ¬2 ∣ D) (hx : 4 ∣ x.num) :
    Tangent (D:ℚ_[2]) (x:ℚ_[2]) (y:ℚ_[2]) := by
  have hden : ¬(2:ℤ)∣(x.den:ℤ) := by
    intro h
    have n : (2:ℤ) ∣ x.num := dvd_trans (by decide : (2:ℤ)∣4) hx
    have d : (2:ℕ) ∣ x.den := by exact_mod_cast h
    exact Nat.prime_two.not_dvd_one (x.reduced ▸ Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr n) d)
  have hr : ¬(2:ℤ)∣(x.den:ℤ)*D := mt Int.prime_two.dvd_mul.mp (not_or.mpr ⟨hden,hD⟩)
  obtain ⟨k,hk⟩ := hx
  obtain ⟨u,hu⟩ := lift_quartic hr (2*x.den) (8*k) (k*D)
  have hD₂ : (D : ZMod 2)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hD
  have h2 : (2:ZMod 2)=0 := by decide
  apply direct (a:=((2*u:ℤ_[2]):ℚ_[2])) (by exact_mod_cast e)
  · have eq : (x.num:ℤ_[2])*(2*(2*u)^3-D) =
        (x.den:ℤ_[2])*(2*u)*(2*D-(2*u)^3) := by
      rw [hk]
      push_cast at hu ⊢
      linear_combination -4*hu
    have eq' : (x.num:ℚ_[2])*(2*((2*u:ℤ_[2]):ℚ_[2])^3-D) =
        (x.den:ℚ_[2])*((2*u:ℤ_[2]):ℚ_[2])*(2*D-((2*u:ℤ_[2]):ℚ_[2])^3) := by
      exact congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) eq
    have nd : (x.den:ℚ_[2])≠0 := by exact_mod_cast x.den_ne_zero
    have hn : (x:ℚ_[2])*x.den=x.num := by exact_mod_cast Rat.mul_den_eq_num x
    apply mul_left_cancel₀ nd
    linear_combination eq' + (2*((2*u:ℤ_[2]):ℚ_[2])^3-D)*hn
  · have hn : (D:ℤ_[2])+(2*u)^3 ≠ 0 := by
      intro h
      have hh := congrArg PadicInt.toZMod h
      simp [map_ofNat,h2,hD₂] at hh
    exact fun h => hn (Subtype.ext h)
  · have hn : 2*(2*u)^3-(D:ℤ_[2]) ≠ 0 := by
      intro h
      have hh := congrArg PadicInt.toZMod h
      simp [map_ofNat,h2,hD₂] at hh
    exact fun h => hn (Subtype.ext h)

private theorem swap {D x y : ℚ_[2]} (h : Tangent D y x) : Tangent D x y := by
  obtain ⟨a,b,e,n,hx,hy⟩ := h
  exact ⟨b,a,by rwa [add_comm],Ne.symm n,by linear_combination -hy,by linear_combination -hx⟩

set_option maxHeartbeats 1800000 in
private theorem tangent_table : ∀ a b d : ZMod 8, a=1 ∨ b=1 ∨ d=1 →
    ∀ D : ZMod 8, D≠0 → a^3+b^3=D*d^3 →
    let p := d*(a^3-b^3)
    let r := a*(a^3+2*b^3)
    let s := -b*(2*a^3+b^3)
    (2*p=0 ∧ 4*r≠0) ∨ (2*D=0 ∧ 4*p=0 ∧ 4*r≠0) ∨
    (4*D≠0 ∧ 4*p≠0 ∧ (2*r=0 ∨ 2*s=0)) := by
  decide

private theorem cancel₈ : ∀ p r t x : ZMod 8, x*p=t*r →
    ∀ v : ZMod 8, v*p=0 → 4*r≠0 → v*t=0 := by
  decide

private theorem two₈ (x : ℤ) : 4*(x:ZMod 8)=0 ↔ 2∣x := by
  rw [show (4:ZMod 8)=((4:ℤ):ZMod 8) by decide,←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

private theorem four₈ (x : ℤ) : 2*(x:ZMod 8)=0 ↔ 4∣x := by
  rw [show (2:ZMod 8)=((2:ℤ):ZMod 8) by decide,←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

private theorem necessary {D : ℤ} (hD : ¬8 ∣ D) {x y : ℚ} (e : x^3+y^3=D)
    (h : Tangent (D:ℚ_[2]) (x:ℚ_[2]) (y:ℚ_[2])) :
    4 ∣ x.den ∨ 4 ∣ D ∧ 2 ∣ x.den ∨ ¬2 ∣ D ∧ (4 ∣ x.num ∨ 4 ∣ y.num) := by
  classical
  obtain ⟨a,b,he,_,hx,hy⟩ := h
  let s : Finset ℚ_[2] := {a,b,1}
  obtain ⟨m,hm,hmax⟩ := s.exists_max_image (fun x => ‖x‖) ⟨1,by simp [s]⟩
  have ha : ‖a‖ ≤ ‖m‖ := hmax a (by simp [s])
  have hb : ‖b‖ ≤ ‖m‖ := hmax b (by simp [s])
  have hc : ‖(1:ℚ_[2])‖ ≤ ‖m‖ := hmax 1 (by simp [s])
  have hn : m≠0 := by intro he; norm_num [he] at hc
  let A : ℤ_[2] := ⟨a/m,by rw [norm_div]; exact div_le_one_of_le₀ ha (norm_nonneg _)⟩
  let B : ℤ_[2] := ⟨b/m,by rw [norm_div]; exact div_le_one_of_le₀ hb (norm_nonneg _)⟩
  let d : ℤ_[2] := ⟨1/m,by rw [norm_div]; exact div_le_one_of_le₀ hc (norm_nonneg _)⟩
  have hu : A=1 ∨ B=1 ∨ d=1 := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with ma|mb|me
    · left; apply PadicInt.ext
      exact (congrArg (· / m) ma.symm).trans (div_self hn)
    · right; left; apply PadicInt.ext
      exact (congrArg (· / m) mb.symm).trans (div_self hn)
    · right; right; apply PadicInt.ext
      exact (congrArg (· / m) me.symm).trans (div_self hn)
  have eq : A^3+B^3=D*d^3 := by
    apply PadicInt.ext
    change (a/m)^3+(b/m)^3=(D:ℚ_[2])*(1/m)^3
    field_simp
    exact he
  have eqx : (x.num:ℤ_[2])*(d*(A^3-B^3)) = (x.den:ℤ_[2])*(A*(A^3+2*B^3)) := by
    apply PadicInt.ext
    change (x.num:ℚ_[2])*(1/m*((a/m)^3-(b/m)^3)) =
      (x.den:ℚ_[2])*(a/m*((a/m)^3+2*(b/m)^3))
    have hnum : (x:ℚ_[2])*x.den=x.num := by exact_mod_cast Rat.mul_den_eq_num x
    rw [←hnum]
    field_simp
    linear_combination hx
  have eqy : (y.num:ℤ_[2])*(d*(A^3-B^3)) = (x.den:ℤ_[2])*(-B*(2*A^3+B^3)) := by
    rw [same_den e]
    apply PadicInt.ext
    change (y.num:ℚ_[2])*(1/m*((a/m)^3-(b/m)^3)) =
      (y.den:ℚ_[2])*(-(b/m)*(2*(a/m)^3+(b/m)^3))
    have hnum : (y:ℚ_[2])*y.den=y.num := by exact_mod_cast Rat.mul_den_eq_num y
    rw [←hnum]
    field_simp
    linear_combination hy
  let f : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have h₁ := congrArg f eq
  have h₂ := congrArg f eqx
  have h₃ := congrArg f eqy
  simp only [map_add,map_mul,map_sub,map_intCast,map_natCast,map_neg,map_ofNat,map_pow]
    at h₁ h₂ h₃
  have hu' : f A=1 ∨ f B=1 ∨ f d=1 := by rcases hu with h|h|h <;> simp [h]
  have hD' : (D : ZMod 8)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hD
  rcases tangent_table _ _ _ hu' _ hD' h₁ with ⟨p,r⟩|⟨u,p,r⟩|⟨u,p,r⟩
  · left
    have hh := cancel₈ _ _ _ _ h₂ _ p r
    exact_mod_cast (four₈ x.den).mp (by simpa using hh)
  · right; left
    refine ⟨(four₈ D).mp u,?_⟩
    have hh := cancel₈ _ _ _ _ h₂ _ p r
    exact_mod_cast (two₈ x.den).mp (by simpa using hh)
  · right; right
    refine ⟨mt (two₈ D).mpr u,?_⟩
    rcases r with r|r
    · exact Or.inl ((four₈ x.num).mp (cancel₈ _ _ _ _ h₂.symm _ r p))
    · exact Or.inr ((four₈ y.num).mp (cancel₈ _ _ _ _ h₃.symm _ r p))

/-- Exact dyadic test, including a simple pole and integral points. -/
theorem dyadic_tangent_iff {D : ℤ} (hD : ¬8 ∣ D) {x y : ℚ} (e : x^3+y^3=D) :
    Tangent (D:ℚ_[2]) (x:ℚ_[2]) (y:ℚ_[2]) ↔
    4 ∣ x.den ∨ 4 ∣ D ∧ 2 ∣ x.den ∨ ¬2 ∣ D ∧ (4 ∣ x.num ∨ 4 ∣ y.num) := by
  refine ⟨necessary hD e,?_⟩
  rintro (h|⟨d,h⟩|⟨d,h|h⟩)
  · exact local_half e (dvd_trans (by decide : 2∣4) h) (fun _ => h)
  · exact pole_half e d h
  · exact small_half e d h
  · exact swap (small_half (by rwa [add_comm]) d h)

/-- The conic with nonzero digit 1 is anisotropic modulo four on primitive
vectors. Coordinates are in the basis 1,ω of the quadratic factor. -/
theorem split_obstruction (t x y a b : ZMod 4)
    (ht : t^2 = a + b) (hx : y^2-x^2 = a-b) (hy : y^2-2*x*y = -b) :
    t≠1 ∧ x≠1 ∧ y≠1 := by
  have h : t^2+(x-2*y)^2=3*y^2 := by linear_combination ht - hx + 2*hy
  exact (by decide : ∀ t x y : ZMod 4, t^2+(x-2*y)^2=3*y^2 →
    t≠1 ∧ x≠1 ∧ y≠1) _ _ _ h

end ThreeCubesResearch.StrictReview
