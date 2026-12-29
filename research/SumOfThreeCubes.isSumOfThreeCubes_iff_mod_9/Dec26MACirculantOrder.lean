import Dec26MACirculantPole

/-! The common denominator t forces exact order 3v₃(t)−1 for P+Q−Zt. -/
namespace ThreeCubesResearch.Circulant

variable {X Y Z m P Q t : ℤ}

theorem pole_order (hm : ¬3∣m) (hs : X^3+Y^3+Z^3=3*m)
    (hp : P^3+Q^3+3*Z*P*Q*t=3*m*t^3) (hg : ¬(3∣P ∧ 3∣Q ∧ 3∣t)) :
    3∣t ∧ ∃ A B : ℤ, ¬3∣A ∧ ¬3∣B ∧ 3*A*(P+Q-Z*t)=t^3*B := by
  obtain ⟨ht,⟨h,hh⟩,hpq⟩ := pole_div hm hs hp hg
  have hz := (z_mod hm hs).2
  let C := 3*h^2-P*Q
  let U := m*t^2-Z*P*Q
  have he : (P+Q)*C=t*U := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    unfold C U
    linear_combination hp-(P+Q)*(P+Q+3*h)*hh
  have h3 : ∀ z : ℤ, 3∣z ↔ (z:ZMod 3)=0 :=
    fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).symm
  rw [h3] at hz ht
  rw [h3,Int.cast_mul] at hpq
  have hc : (C:ZMod 3) ≠ 0 := by
    unfold C
    push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_sub]
    exact neg_ne_zero.mpr hpq
  have hu : (U:ZMod 3) ≠ 0 := by
    unfold U
    push_cast
    rw [ht,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub,mul_assoc]
    exact neg_ne_zero.mpr (mul_ne_zero hz hpq)
  refine ⟨(h3 t).mpr ht,P*Q*C^3,U^3-3*m*C^3,?_,?_,?_⟩
  · rw [h3]
    push_cast
    exact mul_ne_zero hpq (pow_ne_zero _ hc)
  · rw [h3]
    push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_mul,sub_zero]
    exact pow_ne_zero _ hu
  have he' := congrArg (fun x : ℤ => x^3) he
  linear_combination he'-C^3*hp

#print axioms pole_order
end ThreeCubesResearch.Circulant
