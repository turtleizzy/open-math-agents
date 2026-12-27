import Dec27PencilGap

/-! A square criterion in a range containing every exact row of the specified signs. -/
namespace ThreeCubesResearch.QuarticPencil

variable {n U y k s : ℤ}

theorem controls (hu : 0 < U) (hy : y ≤ 0) (hs : 0 < s) (hx : U ≤ s-y)
    (he : (s-y)^2 ≤ k) :
    3 ≤ L U y k s ∧ 3*|H U y k s| ≤ 2*L U y k s := by
  have hk : 1 ≤ k := by nlinarith [sq_nonneg (s-y-1)]
  have hl : 3*k ≤ L U y k s := by
    unfold L
    linarith only [mul_pos hu hs,sq_nonneg y,mul_nonpos_of_nonneg_of_nonpos hu.le hy]
  have hh : |H U y k s| ≤ 2*k := by
    unfold H
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (2*U-3*(s-y)),sq_nonneg (s-y),hk]
    · linarith only [mul_le_mul_of_nonneg_left hx hu.le,sq_nonneg U,he]
  exact ⟨by linarith,by linarith⟩

theorem criterion (hn : n=U*k+y^3) (hn0 : n≠0) (hu : 0 < U) (hy : y ≤ 0)
    (hs : 8*n^2 < s) (hx : U ≤ s-y) :
    (s-y)^3+y^3+(U+y-s)^3=n ↔
      (s-y)^2 ≤ k ∧ IsSquare (value n U y k s) := by
  constructor
  · intro hp
    have hh : H U y k s=0 := (mul_eq_zero.mp ((result hn s).symm.trans
      (sub_eq_zero.mpr hp))).resolve_left hu.ne'
    refine ⟨?_,direct hn hu.ne' hp⟩
    unfold H at hh
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 2*(s-y)-U by omega)]
  · rintro ⟨he,w,hw⟩
    have hsp : 0 < s := by linarith [sq_nonneg n]
    obtain ⟨hl,hb⟩ := controls hu hy hsp hx he
    have hnat : |n| ≤ n^2 := by
      have h : 1 ≤ |n| := abs_pos.mpr hn0
      nlinarith [sq_abs n]
    have hm : 12*|n| ≤ s*L U y k s := by
      linarith only [hnat,hs,sq_nonneg n,mul_le_mul_of_nonneg_left hl hsp.le]
    rw [←sq] at hw
    have hh := force hn0 hs hm hb hw.symm
    exact sub_eq_zero.mp (by rw [result hn,hh,mul_zero])

#print axioms criterion

end ThreeCubesResearch.QuarticPencil
