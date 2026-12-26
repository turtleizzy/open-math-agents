import Dec26PellClasses
import Mathlib.Data.ZMod.Basic

/-! Eliminate the nontrivial square class on the second curve at three. -/
namespace ThreeCubesResearch.PellReturn

theorem no_quartic_int {a b t : ℤ} (cp : IsCoprime a b)
    (h : t^2=3*a^4+6*a^2*b^2-b^4) : False := by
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
    refine ⟨u^2-6*a^2*v^2+9*v^4,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination -h
  exact Int.prime_three.not_isUnit
    (cp.isUnit_of_dvd' (Int.prime_three.dvd_of_dvd_pow ha) ⟨v,hv⟩)

theorem int_square {t : ℚ} {m : ℤ} (h : t^2=(m:ℚ)) : ∃ T : ℤ, T^2=m := by
  have he : t.den^2=1 := by rw [←Rat.den_pow,h,Rat.den_intCast]
  have hd : t.den=1 := Nat.eq_one_of_dvd_one
    (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) (dvd_of_eq he))
  refine ⟨t.num,Rat.intCast_inj.mp ?_⟩
  rw [Int.cast_pow,Rat.coe_int_num_of_den_eq_one hd,h]

theorem no_quartic {w t : ℚ} (h : t^2=3*w^4+6*w^2-1) : False := by
  have ht : (t*w.den^2)^2 =
      ((3*w.num^4+6*w.num^2*(w.den:ℤ)^2-(w.den:ℤ)^4:ℤ):ℚ) := by
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination (w.den:ℚ)^4*h
  obtain ⟨T,hT⟩ := int_square ht
  exact no_quartic_int w.isCoprime_num_den hT

theorem second_curve {U Y : ℚ} (hu : 0 < U)
    (h : U*Y^2=U^2+6*U-3) : ∃ w : ℚ, U=w^2 := by
  obtain ⟨w,hw⟩ := square_classes (c:=6) (k:= -3) (Y:=Y)
    hu (Or.inr rfl) (by push_cast; linear_combination h)
  rcases hw with hw|hw
  · exact ⟨_,hw⟩
  · rw [hw] at h
    exact (no_quartic (w:=w) (t:=w*Y) (by linear_combination h/3)).elim

#print axioms second_curve

end ThreeCubesResearch.PellReturn
