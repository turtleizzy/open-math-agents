import Dec26GUSplitTarget

/-! Equivalent product equations after clearing the split coordinates.
Away from 6B one congruence suffices to remove their denominator. -/

namespace ThreeCubesResearch.GUSplit

theorem level_product {b c d h u v : ℤ} (add : u+v=3*b*c) (sub : u-v=d^3*h) :
    Level b c d h=4*(b^3+h*u*v) := by
  unfold Level
  linear_combination -h*(u+v+3*b*c)*add + h*(u-v+d^3*h)*sub

theorem denominator_test {n b c d h : ℤ} (hn : 4*n=Level b c d h) :
    b^3+8*n+2*d^6*h^3=3*b^2*(3*(b+2*h*c^2)) := by
  unfold Level at hn
  linear_combination 2*hn

theorem denominator_necessary {n b c d h a : ℤ} (hn : 4*n=Level b c d h)
    (ha : d*a=3*(b+2*h*c^2)) : d ∣ b^3+8*n := by
  refine ⟨3*b^2*a-2*d^5*h^3,?_⟩
  linear_combination denominator_test hn - 3*b^2*ha

theorem denominator_sufficient {n b c d h : ℤ} (hn : 4*n=Level b c d h)
    (cp : IsCoprime d (3*b)) (hd : d ∣ b^3+8*n) : d ∣ 3*(b+2*h*c^2) := by
  apply (cp.of_mul_right_left.mul_right
    (cp.of_mul_right_right.pow_right (n:=2))).dvd_of_dvd_mul_left
  rw [← denominator_test hn]
  exact dvd_add hd ⟨2*d^5*h^3,by ring⟩

theorem source_products (n : ℤ) : Source n ↔
    ∃ b c d h a u v : ℤ, 0 < d ∧ IsCoprime c d ∧
      u+v=3*b*c ∧ u-v=d^3*h ∧ n=b^3+h*u*v ∧
      d*a=3*(b+2*h*c^2) ∧ 2 ∣ d^2*h+c*a ∧ d ∣ b^3+8*n := by
  constructor
  · rintro ⟨b,c,d,h,a,hd,cp,ha,⟨w,hw⟩,hn⟩
    let u := d*w-3*h*c^3
    let v := u-d^3*h
    have add : u+v=3*b*c := by
      unfold v u
      linear_combination -d*hw+c*ha
    have sub : u-v=d^3*h := by unfold v; ring
    refine ⟨b,c,d,h,a,u,v,hd,cp,add,sub,?_,ha,⟨w,hw⟩,denominator_necessary hn ha⟩
    exact mul_left_cancel₀ (by decide : (4:ℤ)≠0) (hn.trans (level_product add sub))
  · rintro ⟨b,c,d,h,a,u,v,hd,cp,add,sub,rfl,ha,ev,_⟩
    exact ⟨b,c,d,h,a,hd,cp,ha,ev,(level_product add sub).symm⟩

theorem lift_products {n b c d h u v : ℤ} (hd : 0<d)
    (red : IsCoprime c d) (odd : IsCoprime 2 d) (cp : IsCoprime d (3*b))
    (add : u+v=3*b*c) (sub : u-v=d^3*h)
    (hn : n=b^3+h*u*v) (dv : d ∣ b^3+8*n) : Source n := by
  have lev : 4*n=Level b c d h := by rw [hn,level_product add sub]
  obtain ⟨a,ha⟩ := denominator_sufficient lev cp dv
  refine ⟨b,c,d,h,a,hd,red,ha.symm,?_,lev⟩
  apply odd.dvd_of_dvd_mul_left
  refine ⟨u+3*h*c^3,?_⟩
  linear_combination -sub-add-c*ha

theorem integral_products {n b u v : ℤ} (hn : n=b^3+u*v*(u-v))
    (div : 3*b ∣ u+v) : Source n := by
  obtain ⟨c,hc⟩ := div
  exact lift_products (b:=b) (c:=c) (d:=1) (h:=u-v) (u:=u) (v:=v) (by decide)
    ⟨0,1,by ring⟩ ⟨0,1,by ring⟩ ⟨1,0,by ring⟩ hc (by ring) (by linear_combination hn)
    (one_dvd _)

/-- A nontrivial split denominator at a level divisible by three. -/
theorem example_five : Source (-1329) :=
  lift_products (b:=13) (c:=1) (d:=5) (h:=1) (u:=82) (v:=-43) (by decide)
    ⟨1,0,by ring⟩ (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    (by norm_num [Int.isCoprime_iff_gcd_eq_one]) (by decide) (by decide)
    (by decide) (by decide)

#print axioms source_products
#print axioms lift_products
#print axioms integral_products
#print axioms example_five

end ThreeCubesResearch.GUSplit
