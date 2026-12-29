import Dec29ICNSectionNorm

/-! Removing any common zero with the denominator before extracting the norm. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Polynomial

theorem split_regular {A S D : P} (ha : A≠0) (hc : IsCoprime A D)
    (dv : A ∣ S^3-X*D^3) : Split A := by
  obtain ⟨g,h,q⟩ := hc
  have hr := congrArg (AdjoinRoot.mk A) q
  simp only [map_add,map_mul,map_one,AdjoinRoot.mk_self,mul_zero,zero_add] at hr
  have eq := AdjoinRoot.mk_eq_zero.mpr dv
  simp only [map_sub,map_pow,map_mul,AdjoinRoot.mk_X,sub_eq_zero] at eq
  apply split_root ha ((AdjoinRoot.mk A) S * (AdjoinRoot.mk A) h)
  rw [mul_pow,eq,mul_assoc,← mul_pow,mul_comm _ ((AdjoinRoot.mk A) h),hr,one_pow,mul_one]

theorem split_product {A B S D : P} (ha : A≠0)
    (eq : A*B=S^3-X*D^3)
    (pr : ∀ g : P, Prime g → g ∣ A → g ∣ D → ¬g ∣ B) : Split A := by
  induction k : A.natDegree using Nat.strong_induction_on generalizing A S D with
  | h k ih =>
    by_cases cop : IsCoprime A D
    · exact split_regular ha cop ⟨B,eq.symm⟩
    obtain ⟨g,hg,ga,gd⟩ : ∃ g : P, Prime g ∧ g ∣ A ∧ g ∣ D := by
      by_contra! h
      exact cop (isCoprime_of_prime_dvd (fun e => ha e.1) h)
    have gb := hg.coprime_iff_not_dvd.mpr (pr g hg ga gd)
    have gs : g ∣ S := by
      apply hg.dvd_of_dvd_pow (n:=3)
      rw [show S^3=A*B+X*D^3 by linear_combination -eq]
      exact dvd_add (dvd_mul_of_dvd_left ga _) (dvd_mul_of_dvd_right (dvd_pow gd (by decide)) _)
    obtain ⟨s,hs⟩ := gs
    obtain ⟨d,hd⟩ := gd
    rw [hs,hd,mul_pow,mul_pow,
      show g^3*s^3-X*(g^3*d^3)=g^3*(s^3-X*d^3) by ring] at eq
    have powa : g^3 ∣ A := gb.pow_left.dvd_of_dvd_mul_right ⟨_,eq⟩
    obtain ⟨a,h⟩ := powa
    rw [h] at eq ha
    have anl := (mul_ne_zero_iff.mp ha).2
    rw [h]
    apply split_mul_cube
    rw [h,natDegree_mul (pow_ne_zero 3 hg.ne_zero) anl,natDegree_pow] at k
    have lh := hg.irreducible.natDegree_pos
    rw [mul_assoc] at eq
    refine ih _ (show a.natDegree < _ by omega) anl (S:=s) (D:=d)
      (mul_left_cancel₀ (pow_ne_zero 3 hg.ne_zero) eq) ?_ rfl
    intro l hl la ld
    exact pr l hl (by rw [h]; exact dvd_mul_of_dvd_right la _) (by rw [hd]; exact dvd_mul_of_dvd_right ld _)

#print axioms split_regular
#print axioms split_product
end ThreeCubesResearch.ICN.Section
