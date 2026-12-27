import Dec27MxPatch

/-! Integral rows with arbitrary nonzero norm cofactor. -/
namespace ThreeCubesResearch.GUCone.Approx

structure Flex (n k q z r v : ℤ) : Prop where
  first : q*r=z^3+n+3*k
  second : 3*v=r^2+3*r*z-q

theorem from_eq {a b m : ℤ} (h : a=b) : a ≡ b [ZMOD m] := by rw [h]

variable {n k q z r v m p w H g d : ℤ}

theorem Flex.point (o : Flex n k q z r v)
    (hH : k*H=Norm (z+r) z v) :
    Point n H (z+r) z (H*r+2*v-(z+r)*z) := by
  let g := z+r
  let u := 2*v-g*z
  have en : 4*(k*H)=u^2+3*g^2*z^2 := by rw [hH];unfold Norm u g;ring
  have ek : 4*n+12*k+6*r*u=2*(g+z)*(2*g-z)*(g-2*z) := by
    unfold g u
    linear_combination -4*o.first+4*r*o.second
  change 4*H*n+3*(H*r+2*v-g*z)^2=form H g z
  unfold form
  rw [show g-z=r by unfold g;ring,show H*r+2*v-g*z=H*r+u by unfold u;ring]
  linear_combination H*ek-3*en

theorem Flex.norm_dvd (o : Flex n k q z r v)
    (hk : p∣k) (h3 : IsCoprime p 3) (hq : IsCoprime p q)
    (hw : w^3≡n [ZMOD p]) (hz : z≡w [ZMOD p])
    (eq : q ≡ -2*w^2 [ZMOD p]) : p ∣ Norm (z+r) z v := by
  have hr : r ≡ -w [ZMOD p] := by
    apply cancel hq
    rw [o.first]
    have he := ((hz.pow 3).add hw.symm).add ((Int.modEq_zero_iff_dvd.mpr hk).mul_left 3)
    refine he.trans ?_
    convert (eq.mul_right (-w)).symm using 1
    ring
  have hv : v ≡ 0 [ZMOD p] := by
    apply cancel h3
    rw [o.second]
    refine (((hr.pow 2).add ((hr.mul_left 3).mul hz)).sub eq).trans ?_
    apply from_eq
    ring
  have hg : z+r ≡ 0 [ZMOD p] := by simpa using hz.add hr
  unfold Norm
  apply Int.modEq_zero_iff_dvd.mp
  simpa using ((hv.pow 2).sub ((hv.mul hg).mul hz)).add ((hg.mul hz).pow 2)

theorem Flex.coprime (o : Flex n k q z r v)
    (hh : d∣Norm (z+r) z v) (hd : d≠0) (hc : IsCoprime m d)
    (hL : Clean m ((n+3*k)^2-q^3) z) : IsCoprime d z := by
  apply isCoprime_of_dvd _ _ (fun h => hd h.1)
  intro e he he0 de ez
  have ev : IsCoprime e v := by
    apply isCoprime_of_dvd _ _ (fun h => he0 h.1)
    intro a ha _ ae av
    apply ha
    have az := dvd_trans ae ez
    refine hL a (coprime_factor hc.symm (dvd_trans ae de)).symm ?_ az
    have er : n+3*k ≡ q*r [ZMOD a] := by
      rw [o.first,add_assoc]
      exact Int.modEq_iff_dvd.mpr (by simpa using dvd_pow az (by decide : 3≠0))
    have eq : q ≡ r^2 [ZMOD a] := by
      rw [Int.modEq_iff_dvd,show r^2-q=3*v-3*r*z by linear_combination -o.second]
      exact dvd_sub (dvd_mul_of_dvd_right av _) (dvd_mul_of_dvd_right az _)
    apply Int.modEq_zero_iff_dvd.mp
    refine (((er.trans (eq.mul_right r)).pow 2).sub (eq.pow 3)).trans ?_
    apply from_eq
    ring
  apply he
  apply (ev.pow_right (n:=2)).isUnit_of_dvd
  have hn := dvd_trans de hh
  rw [show v^2=Norm (z+r) z v+(v*(z+r)-(z+r)^2*z)*z by unfold Norm;ring]
  exact dvd_add hn (dvd_mul_of_dvd_right ez _)

end ThreeCubesResearch.GUCone.Approx
