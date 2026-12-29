import Mathlib

/-! Integral formal branches above zero after the change u = 4X. -/
namespace ThreeCubesResearch.ICN.Thue
open PowerSeries
noncomputable section

abbrev ZS := ℤ⟦X⟧
abbrev S := ℚ⟦X⟧
def ι : ZS →+* S := PowerSeries.map (Int.castRingHom ℚ)
def O : Subring S := ι.range

lemma coeff_ι (A : ZS) (k : ℕ) : coeff k (ι A) = ((coeff k A:ℤ):ℚ) := by
  rw [ι,coeff_map]; rfl

lemma ix : ι X = X := map_X _

lemma mem_O (A : ZS) : ι A ∈ O := ⟨A,rfl⟩

lemma coeff_O {A : S} (h : A ∈ O) (k : ℕ) : ∃ n : ℤ, coeff k A = n := by
  obtain ⟨B,rfl⟩ := h
  exact ⟨_,coeff_ι B k⟩

lemma int_roots :
    ∃ r s : ZS, r^3-r+4*X=0 ∧ s^3-s+4*X=0 ∧
    IsUnit (3*r^2-1) ∧ (∃ b : ZS, IsUnit b ∧ 3*s^2-1=2*b) ∧ IsUnit (s-r) := by
  let P : ZS := X-(X^3)*16
  let Q : ZS := X-X^2*3+X^3*2
  have hp : IsUnit (coeff 1 P) := by
    have hx : (X:ZS)^3*16=(16:ℕ) • (X:ZS)^3 := by rw [nsmul_eq_mul]; norm_num [mul_comm]
    unfold P
    rw [hx,map_sub,map_nsmul,coeff_X_pow,coeff_X]
    simp
  have hq : IsUnit (coeff 1 Q) := by
    have hx : (X:ZS)^2*3=(3:ℕ) • (X:ZS)^2 := by rw [nsmul_eq_mul]; norm_num [mul_comm]
    have hy : (X:ZS)^3*2=(2:ℕ) • (X:ZS)^3 := by rw [nsmul_eq_mul]; norm_num [mul_comm]
    unfold Q
    rw [hx,hy,map_add,map_sub,map_nsmul,map_nsmul,coeff_X_pow,coeff_X_pow,coeff_X]
    simp
  let A := P.substInvOfIsUnit hp
  let B := Q.substInvOfIsUnit hq
  have a : A-A^3*16=X := by
    have h := subst_substInvOfIsUnit_right P (by simp [P]) hp
    have t : HasSubst A := HasSubst.substInvOfIsUnit P hp
    change subst A (X-X^3*16)=X at h
    rw [← coe_substAlgHom t,map_sub,map_mul,map_pow,map_ofNat,coe_substAlgHom,subst_X t] at h
    exact h
  have b : B-B^2*3+B^3*2=X := by
    have h := subst_substInvOfIsUnit_right Q (by simp [Q]) hq
    have t : HasSubst B := HasSubst.substInvOfIsUnit Q hq
    change subst B (X-X^2*3+X^3*2)=X at h
    rw [← coe_substAlgHom t,map_add,map_sub,map_mul,map_mul,map_pow,map_pow,map_ofNat,
      map_ofNat,coe_substAlgHom,subst_X t] at h
    exact h
  have aa : constantCoeff A=0 := constantCoeff_substInvOfIsUnit _ _
  have bb : constantCoeff B=0 := constantCoeff_substInvOfIsUnit _ _
  refine ⟨4*A,1-2*B,?_,?_,?_,⟨1-6*B+6*B^2,?_,?_⟩,?_⟩
  · linear_combination -4*a
  · linear_combination -4*b
  · simp [isUnit_iff_constantCoeff,aa]
  · simp [isUnit_iff_constantCoeff,bb]
  · ring
  · simp [isUnit_iff_constantCoeff,aa,bb]

structure Branch (r v w : S) : Prop where
  root : r^3-r+4*X=0
  rO : r ∈ O
  vO : v ∈ O
  wO : w ∈ O
  inv : w*v=1
  mult : (3*r^2-1)*v=1 ∨ (3*r^2-1)*v=2

theorem branches :
    ∃ r v w s b c z : S, Branch r v w ∧ Branch s b c ∧ z ∈ O ∧ z*(s-r)=1 := by
  obtain ⟨r,s,hr,hs,hR,⟨b,hb,he⟩,hS⟩ := int_roots
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hR
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hb
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hS
  refine ⟨ι r,ι v,ι (3*r^2-1),ι s,ι a,ι b,ι z,
    ⟨?_,mem_O _,mem_O _,mem_O _,?_,Or.inl ?_⟩,
    ⟨?_,mem_O _,mem_O _,mem_O _,?_,Or.inr ?_⟩,mem_O _,?_⟩
  · simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,ix] using congrArg ι hr
  · rw [← map_mul,hv,map_one]
  · simpa only [map_mul,map_sub,map_pow,map_ofNat,map_one] using congrArg ι hv
  · simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,ix] using congrArg ι hs
  · rw [← map_mul,ha,map_one]
  · have t : (3*s^2-1)*a=2 := by rw [he,mul_assoc,ha,mul_one]
    simpa only [map_mul,map_sub,map_pow,map_ofNat,map_one] using congrArg ι t
  · rw [← map_sub,mul_comm,← map_mul,hz,map_one]

#print axioms int_roots
#print axioms branches
end
end ThreeCubesResearch.ICN.Thue
