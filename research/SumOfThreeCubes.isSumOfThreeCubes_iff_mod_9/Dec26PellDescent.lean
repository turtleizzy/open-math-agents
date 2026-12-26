import Dec26PellSecond
import Dec26PellHeight

/-! A rational 2-descent on y² = t³ + 1, using only arithmetic of
reduced fractions and positivity. Here x=t+1 and Y=y/x. -/
namespace ThreeCubesResearch.PellReturn

theorem choose_square {x Y : ℚ} (hx : 0 < x)
    (h : x*Y^2=x^2-3*x+3) :
    ∃ q u : ℚ, 0 < q ∧ q=u^2 ∧ q*Y^2=q^2-3*q+3 ∧ (q=x ∨ q*x=3) := by
  obtain ⟨w,hw⟩ := square_classes (c:= -3) (k:=3) (Y:=Y)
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
    (h : X*Y^2=X^2-3*X+3) :
    ∃ U w : ℚ, 0 < U ∧ U=w^2 ∧ 4*X*U=U^2+6*U-3 := by
  have hv : (u*Y)^2=X^2-3*X+3 := by rw [mul_pow,←hu,h]
  let A := 2*X-3+2*u*Y
  let B := 2*X-3-2*u*Y
  have hp : A*B= -3 := by
    dsimp [A,B]
    linear_combination -4*hv
  have hs : A+B=4*X-6 := by dsimp [A,B];ring
  have he : ∃ U : ℚ, 0 < U ∧ 4*X*U=U^2+6*U-3 := by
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
    (h : X*Y^2=X^2-3*X+3) :
    ∃ x v w : ℚ, 0 < x ∧ x=v^2 ∧ x*w^2=x^2-3*x+3 ∧
      4*X*x*(x^2-3*x+3)=(x^2-3)^2 := by
  obtain ⟨U,w,hU,hw,he⟩ := second_lift hu h
  let q := (U+3+2*u*w)/2
  have hq : q*w^2=q^2-3*q+3 := by
    rw [←hw]
    dsimp [q]
    rw [hu,hw] at he
    rw [hw]
    linear_combination -he/4
  have hp : 0 < q := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg w),sq_nonneg q]
  obtain ⟨x,v,hx,hv,hx',_⟩ := choose_square hp hq
  refine ⟨x,v,w,hx,hv,hx',?_⟩
  rw [←hw] at hx'
  linear_combination (x^2+3+(U+3)*x-4*X*x)*hx'+x^2*he

theorem square_descent {X Y u : ℚ} (hu : X=u^2)
    (h : X*Y^2=X^2-3*X+3) : X=1 := by
  by_contra hn
  obtain ⟨x,v,w,hy,hv,hw,he⟩ := half_square hu h
  have hd := denominator_step hy hn he
  have e := square_descent hv hw
  rw [e] at he
  apply hn
  linarith
termination_by X.den

theorem first_curve {x Y : ℚ} (hx : 0 < x) (h : x*Y^2=x^2-3*x+3) :
    x=1 ∨ x=3 := by
  obtain ⟨q,u,_,hu,he,hor⟩ := choose_square hx h
  have hv := square_descent hu he
  rcases hor with rfl|hor
  · exact Or.inl hv
  · rw [hv,one_mul] at hor
    exact Or.inr hor

#print axioms first_curve

end ThreeCubesResearch.PellReturn
