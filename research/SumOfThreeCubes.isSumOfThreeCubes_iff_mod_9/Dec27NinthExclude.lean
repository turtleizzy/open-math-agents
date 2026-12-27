import Dec27NinthSharp

/-! At any surviving pole the outer cubes are distinct and the next quadratic gap is a unit. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {K : Type*} [Field K] {u v w : K}

theorem distinct_outer (p3 : (3:K)≠0) (f : u^3+v^3+w^3=0)
    (c : v^2=u*w) (hw : w≠0) : u^3≠w^3 := by
  intro e
  have a : v^3= -2*w^3 := by linear_combination f-e
  have b : (v^3)^2=u^3*w^3 := by rw [show (v^3)^2=(v^2)^3 by ring,c,mul_pow]
  rw [a,e] at b
  exact (mul_ne_zero p3 (pow_ne_zero 6 hw)) (by linear_combination b)

theorem distinct_gaps (p3 : (3:K)≠0) (f : u^3+v^3+w^3=0)
    (c : v^2=u*w) (hw : w≠0) : w^2≠v*u := by
  intro e
  apply distinct_outer p3 f c hw
  apply mul_right_cancel₀ (pow_ne_zero 3 hw)
  calc
    u^3*w^3 = (v^2)^3 := by rw [c,mul_pow]
    _ = (v^3)^2 := by ring
    _ = (w^3)^2 := by
      have h : v^3=w^3 := by linear_combination v*c-w*e
      rw [h]
    _ = w^3*w^3 := by ring

variable {n d x y z : ℤ}

theorem Source.exclude (h : Source n d x y z) {p : ℕ} (hp : p.Prime)
    (hd : (p:ℤ)∣d) (hc : (p:ℤ)∣gap x y z) :
    ¬ (p:ℤ)∣left x y z ∧ ¬ (p:ℤ)∣gap y z x := by
  let : Fact p.Prime := ⟨hp⟩
  have e : (3:ZMod p) ≠ 0 := by
    intro e
    have v := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp e
    have u := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp v
    subst p
    exact no_three h hd hc
  have hf : (p:ℤ)∣x^3+y^3+z^3 := by
    rw [h.level]
    exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide : 3≠0))) _
  have g : (y:ZMod p)^2=x*z := sub_eq_zero.mp (by
    unfold gap at hc
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc)
  have f : (x:ZMod p)^3+y^3+z^3=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hf
  have a := units f g (by
    rintro ⟨hx,hy,hz⟩
    exact h.prim p hp hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz))
  constructor
  · intro t
    apply distinct_outer e f g a.2.2
    unfold left at t
    exact sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr t)
  intro t
  apply distinct_gaps e f g a.2.2
  unfold gap at t
  exact sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr t)

#print axioms Source.exclude

end ThreeCubesResearch.Ninth
