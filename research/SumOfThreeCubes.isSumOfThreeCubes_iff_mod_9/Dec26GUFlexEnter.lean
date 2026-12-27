import Dec26GUFlexStart

/-! Enter a prescribed side of the indefinite quadratic form,
without changing the three input classes. -/
namespace ThreeCubesResearch.GUFlex.Moving

private theorem large_parameter {q h : ℤ} (nq : q<0) (hp : 0<h) (r m l : ℤ) :
    ∃ N : ℤ, r+N*m+N^2*q<0 ∧ l-N*h<0 := by
  let N := |r|+|m|+|l|+1
  have np : 0<N := by unfold N;positivity
  have lo : m+r<N := by unfold N;linarith [le_abs_self r,le_abs_self m,abs_nonneg l]
  have lo' : m<N := by unfold N;linarith [le_abs_self m,abs_nonneg r,abs_nonneg l]
  have lo'' : l<N := by unfold N;linarith [le_abs_self l,abs_nonneg m,abs_nonneg r]
  refine ⟨N,?_,?_⟩
  · have hh := mul_nonneg (show 0≤N-1 by omega) (sub_nonneg.mpr lo'.le)
    have hd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (show q+1≤0 by omega)
    nlinarith only [lo,hh,hd]
  · nlinarith only [lo'',mul_nonneg np.le (show 0≤h-1 by omega)]

variable {a A M x y z s X W : ℤ}

theorem enter (p : Start a A M x y z s X W) (ha : a≤ -4) (hn : A≠0) (hm : 0<M) :
    ∃ t Z w : ℤ, Start a A M x y z t Z w ∧ 0<t ∧ V a Z w<0 := by
  let L := period a A M
  let R := L*(a^2+3)
  let T := L*(4*a)
  have np := (coeff_pos ha).1
  have lp : 0<L := by unfold L period;positivity
  have e : V a R T=L^2*V a (a^2+3) (4*a) := by unfold V R T;ring
  have neg : V a R T<0 := e.trans_lt (mul_neg_of_pos_of_neg (by positivity) (signs ha).1)
  have pos : 0<B a*R+b a*T := by
    rw [show B a*R+b a*T=L*(B a*(a^2+3)+4*a*b a) by unfold R T;ring]
    exact mul_pos lp (signs ha).2.2
  let m := -2*(ThreeCubesResearch.GUFlex.Moving.e a)*X*R-f a*(X*T+W*R)-2*c a*W*T
  obtain ⟨N,hq,hl⟩ := large_parameter neg pos (V a X W) m (B a*X+b a*W)
  obtain ⟨t,r⟩ := p.move (X':=X-N*R) (W':=W-N*T)
    ⟨-N*(a^2+3),by unfold R L;ring⟩ ⟨-N*(4*a),by unfold T L;ring⟩
  refine ⟨t,_,_,r,?_,?_⟩
  · have he : 0<P a*A^2*t := by linarith only [hl,r.line]
    exact pos_of_mul_pos_right he (by positivity)
  · rw [show V a (X-N*R) (W-N*T)=V a X W+N*m+N^2*V a R T by
      unfold V m;ring]
    exact hq

#print axioms enter
end ThreeCubesResearch.GUFlex.Moving
