import Dec29FXWildDerivative

/-! Frobenius descent and the two congruences excluding a nonconstant factor. -/
namespace ThreeCubesResearch.FX.WildTwo

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

variable {A B B₁ P P₁ W Z : R} {n : F}

theorem change_base (db : A ∣ B-B₁) (dp : A^3 ∣ P-P₁)
    (d : A^2 ∣ (P+1)^3) (eq : A^3 ∣ B^2 * (P+1)^3 + A^2 * (P-1)^2) :
    A^3 ∣ B₁^2 * (P₁+1)^3 + A^2 * (P₁-1)^2 := by
  have d1 : A^3 ∣ (B^2-B₁^2)*(P+1)^3 := by
    rw [pow_succ' A 2]
    exact mul_dvd_mul (db.trans (sub_dvd_pow_sub_pow _ _ _)) d
  have d2 : A^3 ∣ B₁^2*((P+1)^3 - (P₁+1)^3) := by
    apply dvd_mul_of_dvd_right
    apply Dvd.dvd.trans _ (sub_dvd_pow_sub_pow _ _ _)
    rwa [add_sub_add_right_eq_sub]
  have d3 : A^3 ∣ A^2*((P-1)^2 - (P₁-1)^2) := by
    apply dvd_mul_of_dvd_right
    apply Dvd.dvd.trans _ (sub_dvd_pow_sub_pow _ _ _)
    rwa [sub_sub_sub_cancel_right]
  convert dvd_sub (dvd_sub (dvd_sub eq d1) d2) d3 using 1
  ring

theorem stop (co : IsCoprime A B)
    (eq : A^3 ∣ B^2 * (C n * B^9+1)^3 + A^2 * (C n * B^9-1)^2) :
    A.natDegree = 0 := by
  generalize hn : A.natDegree = k
  induction k using Nat.strong_induction_on generalizing A B with
  | h j ih =>
    by_contra hj
    have ha : A.natDegree ≠ 0 := hn.symm ▸ hj
    have hp : derivative (C n * B^9) = 0 := by
      rw [derivative_mul,derivative_C,WildStop.ninth_derivative,zero_mul,mul_zero,add_zero]
    obtain ⟨da,db⟩ := descent_diff ha co hp eq
    have dr := WildStop.remainder ha da db
    have d : A^2 ∣ (C n * B^9+1)^3 := by
      apply (co.pow_left.pow_right (n:=2)).dvd_of_dvd_mul_left
      exact (dvd_add_left (dvd_mul_right ..)).mp ((pow_dvd_pow A (by decide : 2 ≤ 3)).trans eq)
    have b : A ∣ B - B % A := by
      rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
      exact dvd_mul_right _ _
    have p : A^3 ∣ C n * B^9 - C n * (B%A)^9 := by
      rw [←mul_sub,show (9:ℕ)=3^2 by decide,←sub_pow_char_pow]
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow A (by decide : 3 ≤ 3^2)).trans (pow_dvd_pow_of_dvd b _)) _
    have e := change_base b p d eq
    have hd := congrArg natDegree (expand_contract 3 da (by decide))
    rw [natDegree_expand] at hd
    have lower : (contract 3 A).natDegree < j := by omega
    have c : IsCoprime (contract 3 A) (contract 3 (B%A)) := by
      apply (isCoprime_expand (by decide : 3 ≠ 0)).mp
      rw [expand_contract 3 da (by decide),expand_contract 3 dr (by decide)]
      exact WildStop.next_coprime co
    have h0 : (contract 3 A).natDegree = 0 := by
      apply ih _ lower c _ rfl
      apply WildStop.reflect
      simpa only [map_pow,map_add,map_sub,map_mul,map_one,expand_C,
        expand_contract 3 da (by decide),expand_contract 3 dr (by decide)] using e
    omega

theorem substitute (co : IsCoprime A B)
    (e : A^3 ∣ Z^3 - (B*W^2)*A^2) (z : Z = W+B^3)
    (b : A^2 ∣ Z + B^3*(P+1)) :
    A^3 ∣ B^2 * (P+1)^3 + A^2 * (P-1)^2 := by
  have d : A ∣ Z + B^3*(P+1) := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans b
  have d1 : A^3 ∣ Z^3 + (B^3*(P+1))^3 := by
    rw [←add_pow_char]
    exact pow_dvd_pow_of_dvd d _
  have d2 : A ∣ W + B^3*(P-1) := by
    rw [z,show W + B^3 + B^3*(P+1) = W + B^3*(P-1) by
      have h : (3:R) = 0 := by exact_mod_cast (CharP.cast_eq_zero R 3)
      linear_combination B^3*h] at d
    exact d
  have d3 : A^3 ∣ (B*(W^2-(B^3*(P-1))^2))*A^2 := by
    rw [pow_succ' A 2]
    refine mul_dvd_mul (dvd_mul_of_dvd_right ?_ _) dvd_rfl
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_left d2 _
  apply (co.pow_left.pow_right (n:=7)).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_sub d1 e) d3 using 1
  ring

theorem exclude (hn : n ≠ 0) (co : IsCoprime A B) (z : Z = W+B^3)
    (e : A^3 ∣ Z^3 - (B*W^2)*A^2)
    (l : A^2 ∣ C n + B^3*Z^2 - B^6*Z + B^9) :
    A.natDegree = 0 := by
  have d : A^2 ∣ Z^3 := by
    convert dvd_add ((pow_dvd_pow A (by decide : 2 ≤ 3)).trans e)
      (dvd_mul_left (A^2) (B*W^2)) using 1
    ring
  have h : (C n)^2 = 1 := by
    have u : n^2 = 1 := by
      apply mul_right_cancel₀ hn
      rw [←pow_succ,one_mul]
      exact ZMod.pow_card n
    rw [←map_pow,u,map_one]
  have b : A^2 ∣ Z + B^3*(C n*B^9+1) := by
    convert dvd_sub (dvd_mul_of_dvd_left l (C n*(B^3+Z)))
      (dvd_mul_of_dvd_left d (C n*B^3)) using 1
    linear_combination -(B^3+Z)*h
  exact stop co (substitute co e z b)

#print axioms change_base
#print axioms stop
#print axioms substitute
#print axioms exclude
end ThreeCubesResearch.FX.WildTwo
