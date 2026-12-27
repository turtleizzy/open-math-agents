import Dec26RSUnitThree
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The rational points on b³ = 1+18a³+54a⁶. -/
namespace ThreeCubesResearch.RaySufficiency.GenusFour

open Zsqrtd SqrtThree

theorem odd_den {A B C : ℤ} (cp : IsCoprime A B)
    (h : C^3=B^6+18*A^3*B^3+54*A^6) : ¬2∣B := by
  rintro ⟨b,hb⟩
  rw [hb] at h
  have hm : (C:ZMod 4)^3=2*(A:ZMod 4)^6 := by
    have e := congrArg (fun w:ℤ => (w:ZMod 4)) h
    push_cast at e
    rw [e,mul_pow,mul_pow,show (2:ZMod 4)^6=0 by decide,
      show (2:ZMod 4)^3=0 by decide,show (54:ZMod 4)=2 by decide]
    ring
  have ha : ((2*A:ℤ):ZMod 4)=0 := by
    push_cast
    exact (by decide : ∀ x y : ZMod 4, x^3=2*y^6 → 2*y=0) _ _ hm
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  exact Int.prime_two.not_isUnit (cp.isUnit_of_dvd' (by omega) ⟨b,hb⟩)

theorem three_den {A B C : ℤ} (cp : IsCoprime A B)
    (h : C^3=B^6+18*A^3*B^3+54*A^6) : ¬3∣B := by
  rintro ⟨b,hb⟩
  rw [hb] at h
  have hd : 3∣C^3 := ⟨243*b^6+162*A^3*b^3+18*A^6,by linear_combination h⟩
  obtain ⟨c,hc⟩ := Int.prime_three.dvd_of_dvd_pow hd
  rw [hc] at h
  have ht : c^3=27*b^6+18*A^3*b^3+2*A^6 := by
    apply mul_left_cancel₀ (by decide : (27:ℤ)≠0)
    linear_combination h
  have hm : (c:ZMod 9)^3=2*(A:ZMod 9)^6 := by
    have e := congrArg (fun w:ℤ => (w:ZMod 9)) ht
    push_cast at e
    rw [e,show (27:ZMod 9)=0 by decide,show (18:ZMod 9)=0 by decide]
    ring
  have ha : ((3*A:ℤ):ZMod 9)=0 := by
    push_cast
    exact (by decide : ∀ x y : ZMod 9, x^3=2*y^6 → 3*y=0) _ _ hm
  have had := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  exact Int.prime_three.not_isUnit (cp.isUnit_of_dvd' (by omega) ⟨b,hb⟩)

theorem coprime_conj {z : R} (h : IsCoprime z.re z.im) (h₃ : ¬3∣z.re)
    (h₂ : ¬2∣z.norm) : IsCoprime z (star z) := by
  have ht : IsCoprime z.norm z.re := by
    have hc := (Int.prime_three.coprime_iff_not_dvd.mpr h₃).mul_left
      (h.symm.mul_left h.symm)
    rw [norm_def,sub_eq_neg_add,mul_assoc 3]
    exact hc.neg_left.add_mul_left_left _
  obtain ⟨a,b,hab⟩ := (Int.prime_two.coprime_iff_not_dvd.mpr h₂).symm.mul_right ht
  have htr : ((2*z.re:ℤ):R)=z+star z := by
    ext <;> simp
    ring
  have he := congrArg (fun w:ℤ => (w:R)) hab
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,norm_eq_mul_conj,htr,Int.cast_one] at he
  exact ⟨↑a*star z+↑b,↑b,by linear_combination he⟩

theorem int_factor {x y z : ℤ} (hx : x≠0) (hy : y≠0) (cp : IsCoprime x y)
    (h : x*y=z^3) : ∃ t : ℤ, x=t^3 := by
  obtain ⟨u,w,he,hu⟩ := cube_factor hx hy cp h
    (Int.gcd_dvd_left y z) (Int.gcd_dvd_right y z)
    ⟨Int.gcdA y z,Int.gcdB y z,by
      rw [Int.gcd_eq_gcd_ab,mul_comm y,mul_comm z]⟩
  rcases Int.isUnit_iff.mp hu with hp|hn
  · exact ⟨w,by rw [he,hp,one_mul]⟩
  · exact ⟨-w,by rw [he,hn];ring⟩

#print axioms coprime_conj
#print axioms int_factor

theorem coefficients {r s A : ℤ} (cp : IsCoprime r s) (h : s*(r^2+s^2)=A^3)
    (hr : r≠0) : A=0 := by
  have hs : s=0 := by
    by_contra hs
    have hc : IsCoprime s (r^2+s^2) := by
      rw [sq s]
      exact (cp.symm.pow_right).add_mul_left_right _
    have hp : r^2+s^2≠0 := by nlinarith [sq_pos_of_ne_zero hr]
    obtain ⟨w,hw⟩ := int_factor hs hp hc h
    obtain ⟨t,ht⟩ := int_factor hp hs hc.symm ((mul_comm _ _).trans h)
    have hs' : (s:ℚ)≠0 := by exact_mod_cast hs
    have ht' : (r:ℚ)^2+(s:ℚ)^2=(t:ℚ)^3 := by exact_mod_cast ht
    have hw' : (s:ℚ)=(w:ℚ)^3 := by exact_mod_cast hw
    have h₀ : (w:ℚ)≠0 := by intro e; rw [hw',e] at hs';contradiction
    have hm : ((r:ℚ)/s)^2=((t:ℚ)/w^2)^3-1 := by
      rw [hw'] at ht' ⊢
      field_simp
      linear_combination ht'
    have hz := Minus.mordell hm
    exact (show (r:ℚ)≠0 by exact_mod_cast hr) ((div_eq_zero_iff.mp hz).resolve_right hs')
  rw [hs,zero_mul] at h
  exact eq_zero_of_pow_eq_zero h.symm

theorem integer {A B C : ℤ} (cp : IsCoprime A B)
    (h : C^3=B^6+18*A^3*B^3+54*A^6) : A=0 := by
  have hb₂ := odd_den cp h
  have hb₃ := three_den cp h
  let z : R := ⟨B^3+9*A^3,3*A^3⟩
  have hn : z.norm=C^3 := by
    rw [norm_def,h]
    dsimp [z]
    ring
  have h₂ : ¬2∣z.norm := by
    have ht : 2∣z.norm-B^6 := ⟨9*A^3*B^3+27*A^6,by rw [hn,h];ring⟩
    intro hz
    exact hb₂ (Int.prime_two.dvd_of_dvd_pow (show 2∣B^6 by omega))
  have h₃ : ¬3∣z.re := by
    dsimp [z]
    intro hz
    exact hb₃ (Int.prime_three.dvd_of_dvd_pow (show 3∣B^3 by omega))
  have hc : IsCoprime z.re z.im :=
    (Int.prime_three.coprime_iff_not_dvd.mpr h₃).symm.mul_right
      ((show IsCoprime (B^3) (A^3) from cp.symm.pow_left.pow_right).add_mul_right_left 9)
  obtain ⟨w,hw⟩ := primary_cube (coprime_conj hc h₃ h₂) hn ⟨_,rfl⟩ h₃
  have hcw := Zsqrtd.isCoprime_of_dvd_isCoprime hc
    (show w∣z by rw [hw];exact dvd_pow_self _ (by decide : 3≠0))
  apply coefficients hcw
  · have e := congrArg Zsqrtd.im hw
    simp only [pow_succ,pow_zero,one_mul,re_mul,im_mul] at e
    change 3*A^3=_ at e
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination -e
  · intro e
    apply h₃
    rw [hw]
    simp only [pow_succ,pow_zero,one_mul,re_mul,im_mul,e]
    simp

theorem clear {t : ℚ} {m : ℤ} (h : t^3=(m:ℚ)) : ∃ T : ℤ, T^3=m := by
  have he : t.den^3=1 := by rw [←Rat.den_pow,h,Rat.den_intCast]
  have hd : t.den=1 := Nat.eq_one_of_dvd_one
    (dvd_trans (dvd_pow_self _ (by decide : 3≠0)) (dvd_of_eq he))
  refine ⟨t.num,Rat.intCast_inj.mp ?_⟩
  rw [Int.cast_pow,Rat.coe_int_num_of_den_eq_one hd,h]

theorem rational {a b : ℚ} (h : b^3=1+18*a^3+54*a^6) : a=0 := by
  have ht : (b*a.den^2)^3 =
      (((a.den:ℤ)^6+18*a.num^3*(a.den:ℤ)^3+54*a.num^6:ℤ):ℚ) := by
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination (a.den:ℚ)^6*h
  obtain ⟨C,hC⟩ := clear ht
  exact Rat.num_eq_zero.mp (integer a.isCoprime_num_den hC)

#print axioms integer
#print axioms rational
end ThreeCubesResearch.RaySufficiency.GenusFour
