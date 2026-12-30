import Dec30IXCuspShift
import Dec29MapThreeNorm

/-! Balanced norm quotients with a constant error have degree at least six and both legs long. -/
namespace ThreeCubesResearch.IX.Defect

open Polynomial
variable {p : ℕ} [Fact p.Prime] {X₁ Y Z : ℚ[X]} {n e : ℚ}

private theorem top_cube {P : ℚ[X]} {m : ℕ} (h : P.natDegree ≤ m) :
    (P^3).coeff (3*m)=(P.coeff m)^3 := by
  have h2 : (P*P).natDegree ≤ m+m := le_trans natDegree_mul_le (Nat.add_le_add h h)
  rw [pow_succ,pow_two,show 3*m=m+m+m by omega,coeff_mul_add_eq_of_natDegree_le h2 h,
    coeff_mul_add_eq_of_natDegree_le h h]
  ring

private theorem low_leg (h : row (C n) (C e) X₁ Y Z)
    (hy : Y.natDegree ≠ 0) (hx : X₁.natDegree ≤ Y.natDegree)
    (hz : Z.natDegree ≤ Y.natDegree) :
    X₁.natDegree<Y.natDegree ∨ Z.natDegree<Y.natDegree := by
  by_contra! hbad
  have ex := le_antisymm hx hbad.1
  have ez := le_antisymm hz hbad.2
  have hlow : (C n-C e*Q X₁ Z).natDegree<3*Y.natDegree := by
    have h₁ := natDegree_add_le (X₁^2-X₁*Z) (Z^2)
    have h₂ := natDegree_sub_le (X₁^2) (X₁*Z)
    have h₃ := natDegree_mul_le (p:=X₁) (q:=Z)
    rw [natDegree_pow] at h₁ h₂
    have h₄ := natDegree_C_mul_le e (Q X₁ Z)
    have h₅ := natDegree_sub_le (C n) (C e*Q X₁ Z)
    rw [natDegree_C] at h₅
    unfold Q at *
    omega
  have he : Y^3 = X₁^3+Z^3+(C n-C e*Q X₁ Z) := by
    unfold row Q at h
    unfold Q
    linear_combination h
  have hm := congrArg (fun P : ℚ[X] => P.coeff (3*Y.natDegree)) he
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt hlow,add_zero,coeff_add,top_cube hx,
    top_cube hz,top_cube le_rfl] at hm
  have ny : Y ≠ 0 := by intro h; rw [h,natDegree_zero] at hy; contradiction
  have nx : X₁ ≠ 0 := fun h => hy (by rw [←ex,h,natDegree_zero])
  have nz : Z ≠ 0 := fun h => hy (by rw [←ez,h,natDegree_zero])
  have cx : X₁.coeff Y.natDegree ≠ 0 := by
    rw [←ex,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nx
  have cz : Z.coeff Y.natDegree ≠ 0 := by
    rw [←ez,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _
    cx cz (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ny) hm.symm

theorem balanced (hp : p ≠ 2) (hn : n ≠ 0)
    (hv : ¬ (3:ℤ) ∣ padicValRat p n)
    (h : row (C n) (C e) X₁ Y Z)
    (hy : Y.natDegree ≠ 0) (hx : X₁.natDegree ≤ Y.natDegree)
    (hz : Z.natDegree ≤ Y.natDegree) :
    3 ∣ Y.natDegree ∧ 6 ≤ Y.natDegree ∧
      2*Y.natDegree < 3*min X₁.natDegree Z.natDegree := by
  have hsw : row (C n) (C e) Z Y X₁ := by
    unfold row Q at *
    linear_combination h
  have hpx : 2*Y.natDegree < 3*X₁.natDegree := by
    by_contra! ht
    exact hy (axis_obstruction hp hn hv hsw ht).2.1
  have hpz : 2*Y.natDegree < 3*Z.natDegree := by
    by_contra! ht
    exact hy (axis_obstruction hp hn hv h ht).2.1
  have he : (X₁+Z-C e).natDegree=Y.natDegree := by
    have hv' : ((X₁+Z-C e)*Q X₁ Z).natDegree=3*Y.natDegree := by
      unfold row at h
      rw [←h,natDegree_sub_C,natDegree_pow]
    have hb := natDegree_mul_le (p:=X₁+Z-C e) (q:=Q X₁ Z)
    have hd := natDegree_add_le X₁ Z
    have h₁ := natDegree_add_le (X₁^2-X₁*Z) (Z^2)
    have h₂ := natDegree_sub_le (X₁^2) (X₁*Z)
    have h₃ := natDegree_mul_le (p:=X₁) (q:=Z)
    rw [natDegree_pow] at h₁ h₂
    rw [natDegree_sub_C] at hb ⊢
    unfold Q at *
    omega
  have hn3 : ∀ x : ℚ, x^3 ≠ n := by
    intro x ex
    exact hv ⟨padicValRat p x, by rw [←ex,padicValRat.pow]; norm_num⟩
  have hd : X₁+Z-C e ∣ ThreeCubesResearch.MapThree.res (C n) Y 0 := by
    refine ⟨-C n*Q X₁ Z, ?_⟩
    unfold ThreeCubesResearch.MapThree.res
    unfold row at h
    linear_combination -C n*h
  have h3 := ThreeCubesResearch.MapThree.norm_degree hn3 hd
  rw [he] at h3
  have hlt := low_leg h hy hx hz
  exact ⟨h3,by omega,by omega⟩

#print axioms balanced

end ThreeCubesResearch.IX.Defect
