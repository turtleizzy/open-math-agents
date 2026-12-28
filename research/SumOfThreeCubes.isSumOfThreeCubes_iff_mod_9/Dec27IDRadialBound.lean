import Dec27IDRadialSmall

/-! Two consecutive Pell factors supported on two and three force
small absolute height of the initial reduced rate, unless it is 1. -/
namespace ThreeCubesResearch.ID.Radial
variable {m l : ℤ}

theorem scaled_bound (hl : l≠0) (hs : Smooth (D m l)) : D m l ≤ 6*l^2 := by
  let g : ℤ := Int.gcd m l
  have hm : m/g*g = m := Int.ediv_mul_cancel (Int.gcd_dvd_left m l)
  have he : l/g*g = l := Int.ediv_mul_cancel (Int.gcd_dvd_right m l)
  have hc : IsCoprime (m/g) (l/g) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right hl)
  have hd : D m l = D (m/g) (l/g)*g^2 := by
    calc D m l = D (m/g*g) (l/g*g) := congrArg₂ D hm.symm he.symm
         _ = _ := by unfold D; ring
  have hs' : Smooth (D (m/g) (l/g)) := by
    intro p pr h2 h3 hp
    apply hs p pr h2 h3
    rw [hd]
    exact dvd_mul_of_dvd_left hp _
  have hb := (abs_le.mp (small hc hs')).2
  have hn : l/g ≠ 0 := by
    intro h
    exact hl (by simpa only [h,zero_mul] using he.symm)
  have h : D (m/g) (l/g) ≤ 6*(l/g)^2 := by
    have ht := sq_pos_of_ne_zero hn
    omega
  calc D m l = _ := hd
       _ ≤ 6*(l/g)^2*g^2 := mul_le_mul_of_nonneg_right h (sq_nonneg g)
       _ = 6*l^2 := by rw [mul_assoc,←mul_pow,he]

theorem close (hl : 0<l) (hd : D m l ≤ 6*l^2) : -3*l ≤ m ∧ m ≤ 3*l := by
  unfold D at hd
  constructor
  · by_contra! h
    nlinarith [mul_pos_of_neg_of_neg (show m+3*l<0 by omega) (show 2*m-4*l<0 by omega)]
  · by_contra! h
    nlinarith [mul_pos (show m-3*l>0 by omega) (show 2*m+8*l>0 by omega)]

theorem short_sum (hc : IsCoprime m l) (hs : Smooth (D m l))
    (hs' : Smooth (D (nextM m l) (nextL m l))) (hne : m ≠ l) :
    |m+l| ≤ 2 ∧ |l| ≤ 6 := by
  have hn : D m l ≠ 0 := fun h => not_four hc (by rw [h]; exact dvd_zero _)
  have hpos : 0 < nextL m l := sq_pos_of_ne_zero hn
  have ht := small hc hs
  have hL : nextL m l ≤ 36 := by
    unfold nextL
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    norm_num [sq_abs] at h
    exact h
  have hbound := close hpos (scaled_bound hpos.ne' hs')
  have hgap : |(m-l)*(m+l)^3| ≤ 16 := by
    unfold nextM gap at hbound
    rw [abs_le]
    ring_nf at hbound ⊢
    omega
  have hr : |m+l| ≤ 2 := by
    by_contra! h
    rw [abs_mul,abs_pow] at hgap
    have hn1 := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hn2 := pow_le_pow_left₀ (by decide : (0:ℤ)≤3) (show 3 ≤ |m+l| by omega) 3
    nlinarith
  have hu : (m+l)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hr 2
    norm_num [sq_abs] at h
    exact h
  have hv : (m+2*l)^2 ≤ 18 := by
    have ht' := (abs_le.mp ht).1
    unfold D at ht'
    nlinarith
  have hw : |m+2*l| ≤ 4 := by
    by_contra! bad
    have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) (show 5 ≤ |m+2*l| by omega) 2
    rw [sq_abs] at h
    omega
  exact ⟨hr, by rw [abs_le] at hr hw ⊢; omega⟩

#print axioms scaled_bound
#print axioms short_sum

end ThreeCubesResearch.ID.Radial
