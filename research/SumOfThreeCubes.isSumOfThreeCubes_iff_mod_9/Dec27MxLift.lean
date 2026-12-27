import Dec27MxResolve

/-! Lift a conic row back to matrices while retaining the imposed
congruences on every entry. -/
namespace ThreeCubesResearch.GUCone.Approx
open Dec26GCMatrix Matrix

variable {A m J z r g a b t v H G i k n : ℤ}

theorem lift_norm_part (hH : H∣Norm g z v) (hc : IsCoprime H z)
    (ha : H∣a*z+v) (Gg : H∣G-g) : H∣a^2+a*G+G^2 := by
  apply (hc.pow_right (n:=2)).dvd_of_dvd_mul_left
  obtain ⟨k,hk⟩ := ha
  obtain ⟨d,hd⟩ := Gg
  obtain ⟨w,hw⟩ := hH
  refine ⟨w+k*(a*z-v+g*z)+d*(a+G+g)*z^2,?_⟩
  unfold Norm at hw
  linear_combination (a*z-v+g*z)*hk+hw+(a+G+g)*z^2*hd

theorem make_lift (ha : A*m∣a) (hg : A*m∣G) (hv : A∣v)
    (hm : IsCoprime (A*m) J) (hA : A≠0)
    (hc : IsCoprime J z) (hn : A*J ∣ Norm g z v)
    (he : G=A*J+g) (hz : J∣a*z+v) :
    ∃ i t : ℤ, a*z+v=A*J*i ∧ A*J*t=a^2+a*G+G^2 ∧ m^2∣t := by
  have hj : J∣a^2+a*G+G^2 := lift_norm_part
    ((dvd_mul_left _ _).trans hn) hc hz (by rw [he,add_sub_cancel_right];exact dvd_mul_left _ _)
  have hjA : IsCoprime A J := hm.of_mul_left_left
  have hjm : IsCoprime m J := hm.of_mul_left_right
  have ia : A∣a*z+v := dvd_add
    (dvd_mul_of_dvd_left ((dvd_mul_right _ _).trans ha) _) hv
  obtain ⟨i,hi⟩ := hjA.mul_dvd ia hz
  have hE : A*m^2∣a^2+a*G+G^2 := by
    obtain ⟨u,hu⟩ := ha
    obtain ⟨w,hw⟩ := hg
    rw [hu,hw]
    exact ⟨A*(u^2+u*w+w^2),by ring⟩
  obtain ⟨t,ht⟩ := hjA.mul_dvd ((dvd_mul_right _ _).trans hE) hj
  refine ⟨i,t,hi,ht.symm,?_⟩
  rw [ht,mul_assoc A J] at hE
  exact hjm.pow_left.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hA).mp hE)

theorem produce (hH : H≠0) (hn : k*H=Norm (z+r) z v)
    (hp : Point n H (z+r) z (H*r+2*v-(z+r)*z))
    (hg : G=H+(z+r)) (hi : a*z+v=H*i)
    (ht : H*t=a^2+a*G+G^2) (hb : b=2*G-H+a-t+i) :
    test n t (mat H G z a b t) ∧ (frame (mat H G z a b t)).det= -k := by
  have gg : G-H=z+r := by rw [hg,add_sub_cancel_left]
  have ed : mark H G z a b t=H*r+2*v-(z+r)*z := by
    unfold mark
    rw [hb,hg]
    linear_combination -2*hi
  have ev : data H G z a b t=v := by unfold data;rw [hb];linear_combination -hi
  constructor
  · refine matrix_of_point hH ?_ ht
    rw [ed,gg]
    exact hp

  · have e := (factors H G z a b t).1
    rw [ev,gg,←ht,sub_self,mul_zero] at e
    apply mul_left_cancel₀ hH
    linear_combination e+hn

end ThreeCubesResearch.GUCone.Approx
