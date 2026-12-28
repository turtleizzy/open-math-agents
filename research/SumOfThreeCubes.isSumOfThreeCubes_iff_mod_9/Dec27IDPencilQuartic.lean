import Dec27IDPencilClasses

/-! Local exclusions for the two quartics coming from 2-isogeny descent. -/
namespace ThreeCubesResearch.ID.Pencil

theorem clear {t w : ℚ} {a c b : ℤ}
    (h : t^2=(a:ℚ)*w^4+c*w^2+b) :
    ∃ m e N : ℤ, IsCoprime m e ∧ N^2=a*m^4+c*m^2*e^2+b*e^4 := by
  have he : (t*w.den^2)^2 =
      ((a*w.num^4+c*w.num^2*(w.den:ℤ)^2+b*(w.den:ℤ)^4:ℤ):ℚ) := by
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination (w.den:ℚ)^4*h
  obtain ⟨N,hN⟩ := PellReturn.int_square he
  exact ⟨_,_,N,w.isCoprime_num_den,hN⟩

private theorem modThree {N m : ℤ}
    (h : (N:ZMod 3)^2=2*(m:ZMod 3)^4) : 3 ∣ N ∧ 3 ∣ m := by
  obtain ⟨e,f⟩ := (by decide : ∀ x y : ZMod 3,
    x^2=2*y^4 → x=0 ∧ y=0) _ _ h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp f⟩

private theorem modFour {N m : ℤ}
    (h : (N:ZMod 4)^2=3*(m:ZMod 4)^4) : 2 ∣ N ∧ 2 ∣ m := by
  obtain ⟨e,f⟩ := (by decide : ∀ x y : ZMod 4,
    x^2=3*y^4 → 2*x=0 ∧ 2*y=0) _ _ h
  have e' : (4:ℤ) ∣ 2*N :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact e)
  have f' : (4:ℤ) ∣ 2*m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact f)
  omega

variable {m e N : ℤ}

theorem firstTwo (cp : IsCoprime m e)
    (h : N^2=2*m^4+6*m^2*e^2+ -36*e^4) : False := by
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩ := modThree (N:=N) (m:=m) (by
    have H := congrArg (fun u : ℤ => (u:ZMod 3)) h
    push_cast at H
    rw [H, show (6:ZMod 3)=0 by decide, show (36:ZMod 3)=0 by decide]
    ring)
  have hr : r^2=18*s^4+6*s^2*e^2-4*e^4 := by
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination h
  have he := (modThree (N:=r) (m:=e) (by
    have H := congrArg (fun u : ℤ => (u:ZMod 3)) hr
    push_cast at H
    rw [H,show (18:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide]
    linear_combination (e:ZMod 3)^4 * (by decide : (-4:ZMod 3)=2))).2
  exact Int.prime_three.not_isUnit (cp.isUnit_of_dvd' (dvd_mul_right _ _) he)

theorem secondThree (cp : IsCoprime m e)
    (h : N^2=3*m^4+ -12*m^2*e^2+108*e^4) : False := by
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩ := modFour (N:=N) (m:=m) (by
    have H := congrArg (fun u : ℤ => (u:ZMod 4)) h
    push_cast at H
    rw [H,show (12:ZMod 4)=0 by decide,show (108:ZMod 4)=0 by decide]
    ring)
  have hr : r^2=12*s^4-12*s^2*e^2+27*e^4 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination h
  have he := (modFour (N:=r) (m:=e) (by
    have H := congrArg (fun u : ℤ => (u:ZMod 4)) hr
    push_cast at H
    rw [H,show (12:ZMod 4)=0 by decide,show (27:ZMod 4)=3 by decide]
    ring)).2
  exact Int.prime_two.not_isUnit (cp.isUnit_of_dvd' (dvd_mul_right _ _) he)

theorem secondTwo (cp : IsCoprime m e)
    (h : N^2=2*m^4+ -12*m^2*e^2+162*e^4) : False := by
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩ := modThree (N:=N) (m:=m) (by
    have H := congrArg (fun u : ℤ => (u:ZMod 3)) h
    push_cast at H
    rw [H,show (12:ZMod 3)=0 by decide,show (162:ZMod 3)=0 by decide]
    ring)
  have hr : r^2=18*s^4-12*s^2*e^2+18*e^4 := by
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination h
  have hr' : (3:ℤ) ∣ r^2 := ⟨6*s^4-4*s^2*e^2+6*e^4,by linear_combination hr⟩
  obtain ⟨u,rfl⟩ := Int.prime_three.dvd_of_dvd_pow hr'
  have he : ¬(3:ℤ) ∣ e :=
    fun h' => Int.prime_three.not_isUnit (cp.isUnit_of_dvd' (dvd_mul_right _ _) h')
  have hs : (3:ℤ) ∣ s^2*e^2 := by
    refine ⟨2*s^4+2*e^4-u^2-s^2*e^2,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination hr
  obtain ⟨v,rfl⟩ := Int.prime_three.dvd_of_dvd_pow
    ((Int.prime_three.dvd_or_dvd hs).resolve_right
      fun h' => he (Int.prime_three.dvd_of_dvd_pow h'))
  have hu : u^2=162*v^4-12*v^2*e^2+2*e^4 := by
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination hr
  apply he
  refine (modThree (N:=u) (m:=e) ?_).2
  have H := congrArg (fun w : ℤ => (w:ZMod 3)) hu
  push_cast at H
  rw [H,show (12:ZMod 3)=0 by decide,show (162:ZMod 3)=0 by decide]
  ring

private theorem six_mod (h : N^2=6*m^4-12*m^2*e^2+54*e^4) :
    (3:ℤ) ∣ m ∧ (3:ℤ) ∣ N := by
  have hd : (3:ℤ) ∣ N^2 := ⟨2*m^4-4*m^2*e^2+18*e^4,by linear_combination h⟩
  obtain ⟨r,rfl⟩ := Int.prime_three.dvd_of_dvd_pow hd
  have hr : 3*r^2=2*m^4-4*m^2*e^2+18*e^4 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination h
  have H := congrArg (fun w : ℤ => (w:ZMod 3)) hr
  push_cast at H
  rw [show (3:ZMod 3)=0 by decide,zero_mul,show (18:ZMod 3)=0 by decide,
      zero_mul,add_zero] at H
  have hm : (m:ZMod 3)=0 := (by decide :
    ∀ a b : ZMod 3, 0=2*a^4-4*a^2*b^2 → a=0) _ _ H
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm,dvd_mul_right _ _⟩

theorem secondSix (cp : IsCoprime m e)
    (h : N^2=6*m^4+ -12*m^2*e^2+54*e^4) : False := by
  obtain ⟨⟨s,rfl⟩,⟨r,rfl⟩⟩ := six_mod (m:=m) (e:=e) (N:=N)
    (by linear_combination h)
  have hr : r^2=6*e^4-12*e^2*s^2+54*s^4 := by
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination h
  exact Int.prime_three.not_isUnit
    (cp.isUnit_of_dvd' (dvd_mul_right _ _) (six_mod hr).1)

#print axioms secondSix
#print axioms secondTwo
#print axioms firstTwo
#print axioms secondThree
end ThreeCubesResearch.ID.Pencil
