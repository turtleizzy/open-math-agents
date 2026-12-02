import CubicPath

/-! Secants and tangent planes for targets congruent to ±3 modulo 9.
Here a numerator vector with a denominator divisible by three must be
primitive at three to describe a point genuinely at infinity modulo three. -/

namespace ThreeCubesResearch.SecantsAtThree

open CubicPath

private def reduceThree : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

private theorem at_infinity : ∀ x y z : ZMod 9,
    x^3+y^3+z^3=0 → (reduceThree x≠0 ∨ reduceThree y≠0 ∨ reduceThree z≠0) →
    (reduceThree x)^2+(reduceThree y)^2+(reduceThree z)^2=2 := by decide +kernel

private theorem at_finite : ∀ x y z : ZMod 9, (x^3+y^3+z^3=3 ∨ x^3+y^3+z^3=6) →
    reduceThree x≠0 ∧ reduceThree y=reduceThree x ∧ reduceThree z=reduceThree x := by decide +kernel

private theorem bad_cube : ∀ d : ZMod 9, reduceThree d=0 → d^3=0 := by decide
private theorem good_cube : ∀ n d : ZMod 9, (n=3 ∨ n=6) → reduceThree d≠0 →
    n*d^3=3 ∨ n*d^3=6 := by decide

private theorem mod_nine {n : ℤ} {P : Point ℤ} (hp : On n P) :
    (P 0 : ZMod 9)^3+(P 1 : ZMod 9)^3+(P 2 : ZMod 9)^3=(n:ZMod 9)*(P 3:ZMod 9)^3 := by
  simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul] using
    congrArg (fun t : ℤ => (t:ZMod 9)) hp

private theorem zero_three (u : ℤ) : reduceThree (u:ZMod 9)=0 ↔ (3:ℤ) ∣ u := by
  rw [map_intCast]; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- The polar coefficient cutting out the tangent plane at P is a 3-unit
at every point Q integral at three. -/
theorem unit_polar {n : ℤ} {P Q : Point ℤ}
    (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) (hP : On n P) (hQ : On n Q)
    (hp : 3 ∣ P 3) (hprim : ¬3 ∣ P 0 ∨ ¬3 ∣ P 1 ∨ ¬3 ∣ P 2) (hq : ¬3 ∣ Q 3) :
    ¬3 ∣ mix n P Q := by
  have hn' : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6 := by
    rcases hn with h|h
    · left; exact (ZMod.intCast_eq_intCast_iff _ _ 9).2 h
    · right; exact (ZMod.intCast_eq_intCast_iff _ _ 9).2 h
  have eP := mod_nine hP
  rw [bad_cube _ ((zero_three _).2 hp),mul_zero] at eP
  have hh := at_infinity _ _ _ eP (by
    rcases hprim with h|h|h
    · exact .inl (fun e => h ((zero_three _).1 e))
    · exact .inr (.inl (fun e => h ((zero_three _).1 e)))
    · exact .inr (.inr (fun e => h ((zero_three _).1 e))))
  have eQ := good_cube (n:ZMod 9) (Q 3:ZMod 9) hn' (fun h => hq ((zero_three _).1 h))
  rw [← mod_nine hQ] at eQ
  obtain ⟨hx,hy,hz⟩ := at_finite _ _ _ eQ
  simp only [map_intCast] at hh hx hy hz
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (P 3) 3).2 hp
  intro h
  have bad := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  unfold mix at bad
  push_cast at bad
  rw [hy,hz,hzero] at bad
  have he : (2:ZMod 3)*(Q 0:ZMod 3)=0 := by linear_combination bad-(Q 0:ZMod 3)*hh
  exact mul_ne_zero (by decide : (2:ZMod 3)≠0) hx he

theorem mixed_secant {n : ℤ} {P Q : Point ℤ}
    (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) (hP : On n P) (hQ : On n Q)
    (hp : 3 ∣ P 3) (hprim : ¬3 ∣ P 0 ∨ ¬3 ∣ P 1 ∨ ¬3 ∣ P 2) (hq : ¬3 ∣ Q 3) :
    ¬3 ∣ chord n P Q 3 := by
  have hu := unit_polar hn hP hQ hp hprim hq
  intro h
  have hx : 3 ∣ mix n Q P*P 3 := dvd_mul_of_dvd_right hp _
  have hd : 3 ∣ mix n P Q*Q 3 := (dvd_sub_right hx).mp h
  exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp hd).elim hu hq

/-- If Q is integral at three and P is not, every third rational intersection
on their line has a representative with denominator coprime to three.
The coprime coefficients s,t give the projective line parameter. -/
theorem third_on_line {n s t : ℤ} {P Q : Point ℤ} (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9])
    (hP : On n P) (hQ : On n Q) (hp : 3 ∣ P 3)
    (hprim : ¬3 ∣ P 0 ∨ ¬3 ∣ P 1 ∨ ¬3 ∣ P 2) (hq : ¬3 ∣ Q 3)
    (hs : s≠0) (ht : t≠0) (hst : IsCoprime s t)
    (hr : On n (fun i => s*P i+t*Q i)) : ¬3 ∣ s*P 3+t*Q 3 := by
  have hid : (3*s*t)*(s*mix n P Q+t*mix n Q P)=0 := by
    unfold On at hP hQ hr
    unfold mix
    linear_combination hr-s^3*hP-t^3*hQ
  have he := (mul_eq_zero.mp hid).resolve_left (by positivity)
  have hu := unit_polar hn hP hQ hp hprim hq
  intro h
  have hd : 3 ∣ t*Q 3 := (dvd_add_right (dvd_mul_of_dvd_right hp s)).mp h
  have h3 : Prime (3:ℤ) := by norm_num
  have hdt := (h3.dvd_mul.mp hd).resolve_right hq
  have hds : 3 ∣ s*mix n P Q := by
    rw [show s*mix n P Q = -(t*mix n Q P) by linarith]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hdt _)
  have hs3 := (h3.dvd_mul.mp hds).resolve_right hu
  obtain ⟨a,b,hab⟩ := hst
  have hh : (3:ℤ) ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hs3 _) (dvd_mul_of_dvd_right hdt _)
  norm_num at hh

end ThreeCubesResearch.SecantsAtThree
