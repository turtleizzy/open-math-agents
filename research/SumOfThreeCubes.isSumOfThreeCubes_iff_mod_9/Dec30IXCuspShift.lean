import Dec30IXCuspCurve

/-! The displacement is constant if the smaller coordinate grows at most to the two-thirds power. -/
namespace ThreeCubesResearch.IX.Defect

open Polynomial
variable {X₁ Y Z : ℚ[X]} {n e : ℚ}

private theorem positive_top (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) :
    x^2+x*y+y^2 ≠ 0 := by
  intro he
  rcases h with h|h <;> apply h
  · by_contra hn
    nlinarith [sq_nonneg (x+2*y), sq_pos_of_ne_zero hn]
  · by_contra hn
    nlinarith [sq_nonneg (2*x+y), sq_pos_of_ne_zero hn]

private theorem quad_deg (m : ℕ) (hm : m=max X₁.natDegree Y.natDegree) :
    2*m ≤ (X₁^2+X₁*Y+Y^2).natDegree := by
  by_cases hz : m=0
  · omega
  have hx : X₁.natDegree ≤ m := by omega
  have hy : Y.natDegree ≤ m := by omega
  have hp : X₁.coeff m ≠ 0 ∨ Y.coeff m ≠ 0 := by
    by_cases hh : m=X₁.natDegree
    · left
      rw [hh,coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro h
      rw [h,natDegree_zero] at hh
      contradiction
    · right
      have hh' : m=Y.natDegree := by omega
      rw [hh',coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro h
      rw [h,natDegree_zero] at hh'
      contradiction
  by_contra! h
  have hh := coeff_eq_zero_of_natDegree_lt h
  rw [two_mul,pow_two,pow_two,coeff_add,coeff_add,
      coeff_mul_add_eq_of_natDegree_le hx hx,coeff_mul_add_eq_of_natDegree_le hx hy,
      coeff_mul_add_eq_of_natDegree_le hy hy,←pow_two,←pow_two] at hh
  exact positive_top _ _ hp hh

private theorem shift (h : row (C n) (C e) X₁ Y Z)
    (hz : 3*Z.natDegree ≤ 2*Y.natDegree) :
    ∃ a : ℚ, X₁=Y+C a := by
  let m := max X₁.natDegree Y.natDegree
  have hm : m=max X₁.natDegree Y.natDegree := rfl
  have hx : X₁.natDegree ≤ m := by omega
  have ht : Z.natDegree ≤ m := by omega
  have hQ : (Q X₁ Z).natDegree ≤ 2*m := by
    unfold Q
    have h₁ := natDegree_add_le (X₁^2-X₁*Z) (Z^2)
    have h₂ := natDegree_sub_le (X₁^2) (X₁*Z)
    have h₃ := natDegree_mul_le (p:=X₁) (q:=Z)
    rw [natDegree_pow] at h₁ h₂
    omega
  have he : (X₁-Y)*(X₁^2+X₁*Y+Y^2) = C e*Q X₁ Z-Z^3-C n := by
    unfold row Q at h
    unfold Q
    linear_combination -h
  have hb : ((X₁-Y)*(X₁^2+X₁*Y+Y^2)).natDegree ≤ 2*m := by
    rw [he,natDegree_sub_C]
    have h₁ := natDegree_sub_le (C e*Q X₁ Z) (Z^3)
    have h₂ := natDegree_C_mul_le e (Q X₁ Z)
    rw [natDegree_pow] at h₁
    omega
  have hs : (X₁-Y).natDegree=0 := by
    by_contra hn
    have hd := quad_deg (X₁:=X₁) (Y:=Y) m hm
    have hm' : m ≠ 0 := by
      have := natDegree_sub_le X₁ Y
      omega
    have hu : X₁-Y ≠ 0 := fun h => hn (by rw [h,natDegree_zero])
    have hv : X₁^2+X₁*Y+Y^2 ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hd
      omega
    rw [natDegree_mul hu hv] at hb
    omega
  exact ⟨(X₁-Y).coeff 0,by linear_combination eq_C_of_natDegree_eq_zero hs⟩

variable {p : ℕ} [Fact p.Prime]

private theorem ncube (hv : ¬(3:ℤ) ∣ padicValRat p n) (x : ℚ) : x^3 ≠ n := by
  rintro rfl
  exact hv ⟨padicValRat p x, by simp [padicValRat.pow]⟩

private theorem low_special (hv : ¬(3:ℤ) ∣ padicValRat p n) {a : ℚ}
    (h : row (C n) (C (3*a)) (Y+C a) Y Z) : Y.natDegree=0 := by
  rw [map_mul,map_ofNat] at h
  have hs := (special _ _ _ _).mp h
  rw [←map_pow,←map_sub] at hs
  have hu := C_ne_zero.mpr (sub_ne_zero.mpr (ncube hv a))
  have hd : (Z-C a).natDegree=0 := by
    have h₁ := natDegree_le_of_dvd (show Z-C a ∣ C (a^3-n) from ⟨_,hs⟩) hu
    rwa [natDegree_C,Nat.le_zero] at h₁
  rw [natDegree_sub_C] at hd
  let z := Z.coeff 0
  have hz : Z=C z := eq_C_of_natDegree_eq_zero hd
  rw [hz] at hs
  have ha : a ≠ 0 := by
    intro h₀
    apply ncube hv (-z)
    have hh := congrArg (eval (0:ℚ)) hs
    simp [h₀] at hh
    linear_combination hh
  have dv : 3*C a*Y+(C z-C a)^2 ∣ C (a^3-n) :=
    ⟨C z-C a, by rw [hs,mul_comm]⟩
  have h₁ := natDegree_le_of_dvd dv hu
  have h3 : C (3*a)= (3:ℚ[X])*C a := by simp [map_ofNat]
  rw [←h3,←map_sub,←map_pow,natDegree_add_C,natDegree_C_mul (by exact mul_ne_zero (by norm_num) ha),
    natDegree_C,Nat.le_zero] at h₁
  exact h₁

private theorem low_regular (hp : p ≠ 2) (hn : n ≠ 0)
    (hv : ¬(3:ℤ) ∣ padicValRat p n) {a : ℚ} (ha : 3*a-e ≠ 0)
    (h : row (C n) (C e) (Y+C a) Y Z) : Y.natDegree=0 := by
  have hd := smooth hp hn hv ha
  have hs : (C (2*(3*a-e))*Y + (C e*Z + C (3*a^2-2*a*e)))^2 =
      g (C (-4*(3*a-e))) (C (3*e*(4*a-e))) (C (-6*a^2*e))
        (C (-3*a^4+4*a^3*e-4*(3*a-e)*n)) Z := by
    have hx := square h
    unfold polynomial at hx
    unfold g
    simp only [map_mul,map_sub,map_add,map_neg,map_pow,map_ofNat]
    linear_combination hx
  have hz := curve (mul_ne_zero (by norm_num) ha) hd hs
  rw [eq_C_of_natDegree_eq_zero hz] at hs
  unfold g at hs
  simp only [←map_mul,←map_add,←map_pow] at hs
  have hg := congrArg natDegree hs
  rw [natDegree_pow,natDegree_add_C,natDegree_C_mul (mul_ne_zero (by norm_num) ha),
    natDegree_C] at hg
  omega

theorem axis_obstruction (hp : p ≠ 2) (hn : n ≠ 0)
    (hv : ¬ (3:ℤ) ∣ padicValRat p n)
    (h : row (C n) (C e) X₁ Y Z)
    (hz : 3*Z.natDegree ≤ 2*Y.natDegree) :
    X₁.natDegree=0 ∧ Y.natDegree=0 ∧ Z.natDegree=0 := by
  obtain ⟨a,hx⟩ := shift h hz
  rw [hx] at h
  have hy : Y.natDegree=0 := by
    by_cases ha : 3*a-e=0
    · rw [←sub_eq_zero.mp ha] at h
      exact low_special hv h
    exact low_regular hp hn hv ha h
  rw [hx,natDegree_add_C]
  exact ⟨hy,hy,by omega⟩

#print axioms axis_obstruction

end ThreeCubesResearch.IX.Defect
