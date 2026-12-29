import Dec29RootBarrierCommon

/-! The center itself is integral at every noncube level if the growth rate is below the root. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh XS

variable {n D : ℤ} {A : Vec} {E a b : ℕ} {T : ℕ → Vec}

theorem Fixed.integral {D : ℤ} {A : Vec} {E : ℕ} (f : Fixed n D A E T) (d : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (s : Slow a b T) (rate : 2*a*(a+b)< b^2) :
    ∀ i, D∣A i := by
  by_cases unit : D.natAbs = 1
  · exact fun i => (Int.isUnit_iff.mpr (by simpa using Int.natAbs_eq_iff.mp unit)).dvd
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd unit
  have hd := Int.natCast_dvd.mpr dv
  obtain ⟨e,he⟩ := Int.natCast_dvd.mpr dv
  have hh : e≠0 := fun h => d (by rw [he,h,mul_zero])
  have g : ∀ i, ∃ u, A i=(p:ℤ)*u := f.common_prime d hn s rate hp hd
  choose U hU using g
  have u := (f.divide hp.pos he hU).integral hh hn s rate
  intro i
  rw [he,hU]
  exact mul_dvd_mul_left _ (u i)
termination_by D.natAbs
decreasing_by
  rw [he,Int.natAbs_mul,Int.natAbs_natCast]
  have := hp.one_lt
  have : 0< e.natAbs := Int.natAbs_pos.mpr hh
  nlinarith

theorem Fixed.recover (f : Fixed n D A E T) (d : D≠0)
    (s : Slow a b T) (rate : 2*a*(a+b)< b^2) : Represented n := by
  by_cases h : ∃ y : ℤ, y^3=n
  · obtain ⟨y,e⟩ := h;exact ⟨y,0,0,by simpa using e⟩
  push Not at h
  obtain ⟨x,hx⟩ := f.integral d h s rate 0
  obtain ⟨y,hy⟩ := f.integral d h s rate 1
  obtain ⟨z,hz⟩ := f.integral d h s rate 2
  refine ⟨x,y,z,mul_left_cancel₀ (pow_ne_zero 3 d) ?_⟩
  have e := f.level
  rw [cube,hx,hy,hz] at e
  linear_combination e

#print axioms Fixed.integral
#print axioms Fixed.recover

end ThreeCubesResearch.RootBarrier
