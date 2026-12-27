import Dec26PellSecond

/-! Elementary rational descent on y² = t³ - 1. The construction follows
the proof for y² = t³ + 1 in Dec26PellSecond, Dec26PellHeight and
Dec26PellDescent, reversing the two signs and eliminating the exceptional
small denominators. -/
namespace ThreeCubesResearch.RaySufficiency.Minus
open PellReturn

theorem no_quartic_int {a b t : ℤ} (cp : IsCoprime a b)
    (h : t^2=3*a^4-6*a^2*b^2-b^4) : False := by
  have h3 : (t:ZMod 3)^2+(b:ZMod 3)^4=0 := by
    have e := congrArg (fun u : ℤ => (u:ZMod 3)) h
    push_cast at e
    rw [e,show (3:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide]
    ring
  obtain ⟨ht,hb⟩ := (by decide : ∀ x y : ZMod 3, x^2+y^4=0 → x=0 ∧ y=0) _ _ h3
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  obtain ⟨v,hv⟩ := hb'
  have ha : (3:ℤ) ∣ a^4 := by
    rw [hu,hv] at h
    refine ⟨u^2+6*a^2*v^2+9*v^4,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination -h
  exact Int.prime_three.not_isUnit
    (cp.isUnit_of_dvd' (Int.prime_three.dvd_of_dvd_pow ha) ⟨v,hv⟩)

theorem no_quartic {w t : ℚ} (h : t^2=3*w^4-6*w^2-1) : False := by
  have ht : (t*w.den^2)^2 =
      ((3*w.num^4-6*w.num^2*(w.den:ℤ)^2-(w.den:ℤ)^4:ℤ):ℚ) := by
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination (w.den:ℚ)^4*h
  obtain ⟨T,hT⟩ := int_square ht
  exact no_quartic_int w.isCoprime_num_den hT

theorem second_curve {U Y : ℚ} (hu : 0 < U)
    (h : U*Y^2=U^2-6*U-3) : ∃ w : ℚ, U=w^2 := by
  obtain ⟨w,hw⟩ := square_classes (c:= -6) (k:= -3) (Y:=Y)
    hu (Or.inr rfl) (by push_cast; linear_combination h)
  rcases hw with hw|hw
  · exact ⟨_,hw⟩
  · rw [hw] at h
    exact (no_quartic (w:=w) (t:=w*Y) (by linear_combination h/3)).elim


theorem small_duplication {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : a^2+3*a*b+3*b^2 ≤ 9)
    (hd : 4*a*(a^2+3*a*b+3*b^2) ∣ (a^2-3*b^2)^2) : False := by
  have ha' : a ≤ 1 := by nlinarith
  have hb' : b ≤ 1 := by nlinarith
  revert hd
  interval_cases a
  interval_cases b
  decide

theorem duplication_num {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (cp : IsCoprime a b)
    (hd : 4*a*(a^2+3*a*b+3*b^2) ∣ (a^2-3*b^2)^2) : False := by
  let D := a^2+3*a*b+3*b^2
  have db : IsCoprime D b := by
    rw [show D=a^2+(3*a+3*b)*b by dsimp [D];ring]
    exact cp.pow_left.add_mul_right_left _
  have dc : IsCoprime D (a+2*b) := by
    have d : IsCoprime b (a+2*b) := by
      rw [show a+2*b=a+b*2 by ring]
      exact (cp.add_mul_left_left _).symm
    rw [show D=b^2+(a+2*b)*(a+b) by dsimp [D];ring]
    exact d.pow_left.add_mul_left_left _
  have d9 : D ∣ 9 := by
    apply (db.mul_right dc).pow_right.dvd_of_dvd_mul_right (z:=(b*(a+2*b))^2)
    have hh : D ∣ (a^2-3*b^2)^2 := dvd_trans (dvd_mul_left _ (4*a)) hd
    obtain ⟨m,hm⟩ := hh
    refine ⟨m+D-2*(a^2-3*b^2),?_⟩
    dsimp [D] at *
    linear_combination hm
  exact small_duplication ha hb (Int.le_of_dvd (by decide) d9) hd

theorem duplication_den {a b m k : ℤ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (cp : IsCoprime a b)
    (h : 4*m*a*b*(a^2+3*a*b+3*b^2)=k*(a^2-3*b^2)^2)
    (hkb : k ≤ b) : False := by
  have cs : IsCoprime b (a^2-3*b^2) := by
    rw [show a^2-3*b^2=a^2+b*(-3*b) by ring]
    exact (cp.pow_left.add_mul_left_left _).symm
  have dbk := cs.pow_right.dvd_of_dvd_mul_right
    (show b ∣ k*(a^2-3*b^2)^2 by rw [←h];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have kb := le_antisymm hkb (Int.le_of_dvd hk dbk)
  subst k
  refine duplication_num ha hb cp ⟨m,?_⟩
  apply mul_left_cancel₀ hb.ne'
  linear_combination -h

theorem denominator_step {x X : ℚ} (hx : 0 < x)
    (h : 4*X*x*(x^2+3*x+3)=(x^2-3)^2) : x.den < X.den := by
  by_contra! le
  have he : 4*X.num*x.num*(x.den:ℤ)*(x.num^2+3*x.num*x.den+3*(x.den:ℤ)^2)=
      (X.den:ℤ)*(x.num^2-3*(x.den:ℤ)^2)^2 := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num]
    linear_combination (X.den:ℚ)*(x.den:ℚ)^4*h
  exact duplication_den (Rat.num_pos.mpr hx) (by exact_mod_cast x.den_pos)
    (by exact_mod_cast X.den_pos) x.isCoprime_num_den he (by exact_mod_cast le)

theorem choose_square {x Y : ℚ} (hx : 0 < x)
    (h : x*Y^2=x^2+3*x+3) :
    ∃ q u : ℚ, 0 < q ∧ q=u^2 ∧ q*Y^2=q^2+3*q+3 ∧ (q=x ∨ q*x=3) := by
  obtain ⟨w,hw⟩ := square_classes (c:=3) (k:=3) (Y:=Y)
    hx (Or.inl rfl) (by push_cast; linear_combination h)
  rcases hw with hw|hw
  · exact ⟨x,w,hx,hw,h,Or.inl rfl⟩
  have hw0 : w≠0 := by intro e; rw [e] at hw; linarith
  refine ⟨3/x,1/w,div_pos (by norm_num) hx,?_,?_,Or.inr (div_mul_cancel₀ _ hx.ne')⟩
  · rw [hw]
    field_simp
  · field_simp
    linear_combination h

theorem second_lift {X Y u : ℚ} (hu : X=u^2)
    (h : X*Y^2=X^2+3*X+3) :
    ∃ U w : ℚ, 0 < U ∧ U=w^2 ∧ 4*X*U=U^2-6*U-3 := by
  have hv : (u*Y)^2=X^2+3*X+3 := by rw [mul_pow,←hu,h]
  let A := 2*X+3+2*u*Y
  let B := 2*X+3-2*u*Y
  have hp : A*B= -3 := by
    dsimp [A,B]
    linear_combination -4*hv
  have hs : A+B=4*X+6 := by dsimp [A,B];ring
  have he : ∃ U : ℚ, 0 < U ∧ 4*X*U=U^2-6*U-3 := by
    by_cases ha : 0 < A
    · exact ⟨A,ha,by linear_combination hp-A*hs⟩
    · have hb : 0 < B := by
        by_contra! hb
        linarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.mp ha) hb]
      exact ⟨B,hb,by linear_combination hp-B*hs⟩
  obtain ⟨U,hU,he⟩ := he
  obtain ⟨w,hw⟩ := second_curve (Y:=2*u) hU (by rw [mul_pow,←hu];linear_combination he)
  exact ⟨U,w,hU,hw,he⟩

theorem half_square {X Y u : ℚ} (hu : X=u^2)
    (h : X*Y^2=X^2+3*X+3) :
    ∃ x v w : ℚ, 0 < x ∧ x=v^2 ∧ x*w^2=x^2+3*x+3 ∧
      4*X*x*(x^2+3*x+3)=(x^2-3)^2 := by
  obtain ⟨U,w,hU,hw,he⟩ := second_lift hu h
  let q := (U-3+2*u*w)/2
  have hq : q*w^2=q^2+3*q+3 := by
    rw [←hw]
    dsimp [q]
    rw [hu,hw] at he
    rw [hw]
    linear_combination -he/4
  have hp : 0 < q := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg w),sq_nonneg (2*q+3)]
  obtain ⟨x,v,hx,hv,hx',_⟩ := choose_square hp hq
  refine ⟨x,v,w,hx,hv,hx',?_⟩
  rw [←hw] at hx'
  linear_combination (x^2+3+(U-3)*x-4*X*x)*hx'+x^2*he


theorem square_descent {X Y u : ℚ} (hu : X=u^2)
    (h : X*Y^2=X^2+3*X+3) : False := by
  obtain ⟨x,v,w,hy,hv,hw,he⟩ := half_square hu h
  have hd := denominator_step hy he
  exact square_descent hv hw
termination_by X.den

theorem mordell {t y : ℚ} (h : y^2=t^3-1) : y=0 := by
  by_contra hne
  have ht : 0 < t-1 := by
    by_contra! hl
    have e : t^3-1=(t-1)*(t^2+t+1) := by ring
    have h2 : 0 ≤ t^2+t+1 := by nlinarith [sq_nonneg (2*t+1)]
    exact (sq_pos_of_ne_zero hne).not_ge (h.trans e ▸ mul_nonpos_of_nonpos_of_nonneg hl h2)
  have he : (t-1)*(y/(t-1))^2=(t-1)^2+3*(t-1)+3 := by
    field_simp
    linear_combination h
  obtain ⟨q,u,_,hu,hq,_⟩ := choose_square ht he
  exact square_descent hu hq

#print axioms mordell
end ThreeCubesResearch.RaySufficiency.Minus
