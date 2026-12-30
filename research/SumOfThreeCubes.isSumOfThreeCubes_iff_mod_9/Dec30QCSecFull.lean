import Dec30QCSecBranch

/-! A nonvanishing test suffices on all nondegenerate fibers of the rotated secant. -/
namespace ThreeCubesResearch.QC

open SecantMap

set_option maxHeartbeats 610000

private theorem zero_product {n m s l g : ℚ} (hn : n ≠ 0) (hp : m+n ≠ 0)
    (ht : surface n m 0 s l = 0) (hw : eqS n m 0 g s = 0)
    (hl : eqL n m 0 g s l = 0) : eqG n m 0 g = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num : (12:ℚ) ≠ 0) hn) hp)
  unfold eqG
  unfold surface at ht
  unfold eqS at hw
  unfold eqL at hl
  linear_combination -3*ht - 4*(s^2+g*s+g^2)*hw - s*((m+2*n)*(s+2*g)+3*m*l)*hl

theorem recover {n m b s l : ℚ} (hn : n ≠ 0) (hp : m+n ≠ 0) (hs : s ≠ 0)
    (hc : coeff n m b s ≠ 0) (ht : surface n m b s l = 0)
    (hd : elim n m b s l = 0) :
    Param n m b (inverse n m b s l) s l := by
  by_cases hb : b = 0
  · subst b
    let g := inverse n m 0 s l
    have e : num n m 0 s l-2*coeff n m 0 s*g=0 := by
      unfold g inverse
      field_simp
      ring
    have hl : eqL n m 0 g s l=0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2:ℚ)≠0)
        (pow_ne_zero 2 hc))
      rw [back,e,hd,ht]
      ring
    have hw : eqS n m 0 g s=0 := by
      rw [SecantMap.linear,hl] at e
      linarith
    exact param_iff.mpr ⟨zero_product hn hp ht hw hl,hw,hl⟩
  · exact SecantMap.recover hb hs hc ht hd

theorem inverse_iff {n m b s l : ℚ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : m+n ≠ 0) (hs : s ≠ 0) (ht : surface n m b s l = 0) :
    (∃ g, Param n m b g s l) ↔ elim n m b s l = 0 ∧ coeff n m b s ≠ 0 := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨he,hw,_⟩ := param_iff.mp h
    exact ⟨(invert h).1,coeff_ne hm hn hp hs he hw⟩
  rintro ⟨hd,hc⟩
  exact ⟨_,recover hn hp hs hc ht hd⟩

theorem fiber_iff {n s l u z : ℚ} (hz : z ≠ 0) (hn : n ≠ 0)
    (hp : z^3+n ≠ 0) (hs : s ≠ 0) (h : s^3+3*s*l^2+4*u^3=4*n) :
    ImageAt n s l u z ↔
    fiber n s l u z = 0 ∧ coeff n (z^3) (prod n s u z) s ≠ 0 := by
  have he : surface n (z^3) (prod n s u z) s l=0 := by
    rw [surface,eq_prod hs]
    linear_combination z^6*h
  rw [at_prod hs,inverse_iff (pow_ne_zero 3 hz) hn hp hs he,fiber_value l hs,
    mul_eq_zero,or_iff_right (pow_ne_zero 2 hs)]

#print axioms recover
#print axioms inverse_iff
#print axioms fiber_iff

end ThreeCubesResearch.QC
