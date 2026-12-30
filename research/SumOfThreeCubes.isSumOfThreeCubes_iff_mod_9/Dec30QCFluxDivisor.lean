import Dec30QCFluxDegree

/-! A nonconstant divisor of a near return has degree at least three outside the origin. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m : ℚ} {P Q : Poly} {d h j : ℕ}

variable {n : ℚ} {R : Poly}

theorem small_divisor (hn : ∀ w : ℚ, w^3≠n)
    (hr : R.eval 0≠0) (hd : R.natDegree<3)
    (he : R ∣ P^3-C n*X^(3*d)) : R.natDegree=0 := by
  by_contra hz
  have nr : R≠0 := fun h => hr (by rw [h,eval_zero])
  let := (AdjoinRoot.powerBasis nr).finite
  have hdim : Module.finrank ℚ (AdjoinRoot R) = R.natDegree := by
    rw [(AdjoinRoot.powerBasis nr).finrank,AdjoinRoot.powerBasis_dim]
  let : Nontrivial (AdjoinRoot R) :=
    Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
  obtain ⟨U,V,e⟩ := ICN.Thue.x_coprime_of_eval hr
  have aux := congrArg (AdjoinRoot.mk R) e
  simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] at aux
  have h := AdjoinRoot.mk_eq_zero.mpr he
  rw [map_sub,sub_eq_zero,map_mul,map_pow,map_pow] at h
  let w := (AdjoinRoot.mk R) P*((AdjoinRoot.mk R) U)^d
  have hw : w^3=algebraMap ℚ (AdjoinRoot R) n := by
    unfold w
    rw [mul_pow,h,AdjoinRoot.mk_C]
    change (AdjoinRoot.of R) n * ((AdjoinRoot.mk R) X)^(3*d) *
      (((AdjoinRoot.mk R) U)^d)^3 = (AdjoinRoot.of R) n
    rw [← pow_mul, Nat.mul_comm d 3,mul_assoc,← mul_pow,mul_comm _ ((AdjoinRoot.mk R) U),
      aux,one_pow,mul_one]
  have irr := X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) hn
  have hmin : X^3-C n=minpoly ℚ w :=
    minpoly.eq_of_irreducible_of_monic irr (by simpa [sub_eq_zero] using hw)
      (monic_X_pow_sub_C n (by decide))
  have low := minpoly.natDegree_le (A:=ℚ) w
  rw [← hmin,natDegree_X_pow_sub_C,hdim] at low
  omega

theorem divisor_of_monomial
    (he : E l m P Q=4*C n*X^(3*d)) (hr : R ∣ P) :
    R ∣ (X*Q)^3-C n*X^(3*d) := by
  apply (show IsCoprime R (4:Poly) from
      ⟨0,C (1/4),by norm_num; simp [← map_ofNat C 4,← map_mul]⟩).dvd_of_dvd_mul_left
  have h : P ∣ 4*((X*Q)^3-C n*X^(3*d)) := by
    refine ⟨4*C l*(3*(X*Q)^2-3*X*Q*C l*P+(C l*P)^2) -
      (P^2+3*(C m*P+2*Q)^2),?_⟩
    unfold E cubic at he
    linear_combination he
  exact dvd_trans hr h

theorem strip
    (hp : P.eval 0=0) (hq : Q.eval 0≠0) (hd : 1 < d)
    (he : E l m P Q=4*C n*X^(3*d)) :
    ∃ R : Poly, P=X^3*R ∧ R.eval 0≠0 := by
  have hu : X ∣ P := by simpa using ((dvd_iff_isRoot (a:=0) (p:=P)).mpr hp)
  have h₁ : X^3 ∣ 4*(X*Q-C l*P)^3 :=
    dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (dvd_sub (dvd_mul_right X Q) (dvd_mul_of_dvd_right hu _)) _) _
  have h₂ : X^3 ∣ E l m P Q := by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have h₃ : X^3 ∣ P*(P^2+3*(C m*P+2*Q)^2) := by
    simpa only [E,cubic,add_sub_cancel_left] using dvd_sub h₂ h₁
  have cp : IsCoprime X (P^2+3*(C m*P+2*Q)^2) :=
    ICN.Thue.x_coprime_of_eval (by simp [hp,hq])
  obtain ⟨R,hR⟩ := cp.pow_left.dvd_of_dvd_mul_right h₃
  refine ⟨R,hR,?_⟩
  have red :
      4*(Q-C l*X^2*R)^3 + R*(P^2+3*(C m*P+2*Q)^2) =
        4*C n*X^(3*d-3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R:=ℚ)))
    have pow : X^(3*d) = (X:Poly)^3*X^(3*d-3) := by
      rw [← pow_add,Nat.add_sub_of_le (by omega : 3 ≤ 3*d)]
    unfold E cubic at he
    rw [pow,hR] at he
    rw [hR]
    linear_combination he
  intro hr
  have bad := congrArg (Polynomial.eval 0) red
  simp [hp,hq,hr,show 3*d-3≠0 by omega] at bad

#print axioms small_divisor
#print axioms divisor_of_monomial
#print axioms strip

end
end Flux

end ThreeCubesResearch.QC
