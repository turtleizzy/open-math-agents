import Dec30QCFluxLow

/-! A noncube monomial on the short row has degree nine and is twice a cube up to scaling. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m : ℚ} {P Q : Poly} {d h j : ℕ}

variable {n : ℚ}

theorem degree_shape (hp : P.natDegree ≤ d) (hq : Q.natDegree < d) :
    (X*Q-C l*P).natDegree ≤ d ∧
    (P^2+3*(C m*P+2*Q)^2).natDegree ≤ 2*d := by
  constructor
  · have h := natDegree_mul_le (p:=(X:Poly)) (q:=Q)
    rw [natDegree_X] at h
    have := natDegree_C_mul_le l P
    apply le_trans (natDegree_sub_le _ _)
    omega
  · have h := natDegree_mul_le (p:=(2:Poly)) (q:=Q)
    have := natDegree_C_mul_le m P
    have h' := natDegree_add_le (C m*P) (2*Q)
    have h'' := natDegree_mul_le (p:=(3:Poly)) (q:=(C m*P+2*Q)^2)
    rw [natDegree_ofNat] at h
    rw [natDegree_ofNat,natDegree_pow] at h''
    apply le_trans (natDegree_add_le _ _)
    rw [natDegree_pow]
    omega

theorem degree_E (hp : P.natDegree ≤ d) (hq : Q.natDegree < d) :
    (E l m P Q).natDegree ≤ 3*d := by
  obtain ⟨h1,h2⟩ := degree_shape (l:=l) (m:=m) hp hq
  have h := natDegree_mul_le (p:=(4:Poly)) (q:=(X*Q-C l*P)^3)
  rw [natDegree_ofNat,natDegree_pow] at h
  have := natDegree_mul_le (p:=P) (q:=P^2+3*(C m*P+2*Q)^2)
  unfold E cubic
  apply le_trans (natDegree_add_le _ _)
  omega

theorem top (hn : ∀ w : ℚ, w^3≠n) (hq : Q.natDegree < d)
    (he : E l m P Q=4*C n*X^(3*d)) : d ≤ P.natDegree := by
  by_contra! hp
  obtain ⟨h1,h2⟩ := degree_shape (l:=l) (m:=m) hp.le hq
  have h := natDegree_mul_le (p:=P) (q:=P^2+3*(C m*P+2*Q)^2)
  have z : (P*(P^2+3*(C m*P+2*Q)^2)).coeff (3*d) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have ht := congrArg (fun R : Poly => R.coeff (3*d)) he
  change (E l m P Q).coeff (3*d)=(4*C n*X^(3*d)).coeff (3*d) at ht
  unfold E cubic at ht
  rw [show (4:Poly)=C (4:ℚ) by rw [map_ofNat], mul_assoc (C (4:ℚ)) (C n),
    coeff_add, z, coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_pow_of_natDegree_le h1,
    coeff_X_pow_self] at ht
  exact hn _ (show ((X*Q-C l*P).coeff d)^3 = n by linarith)

theorem monomial (hn : ∀ w : ℚ, w^3≠n)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree < d)
    (hp0 : P.eval 0=0) (hq0 : Q.eval 0≠0)
    (he : E l m P Q=4*C n*X^(3*d)) :
    d=3 ∧ l=0 ∧ m=0 ∧ ∃ e : ℚ, n=2*e^3 := by
  have ht := top hn hq he
  have hpn : P≠0 := by
    intro h
    rw [h,natDegree_zero] at ht
    omega
  have hu : X ∣ P := by simpa using (dvd_iff_isRoot (a:=0) (p:=P)).mpr hp0
  have hd : X^3 ∣ E l m P Q := by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have ha : X^3 ∣ 4*(X*Q-C l*P)^3 :=
    dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (dvd_sub (dvd_mul_right X Q) (dvd_mul_of_dvd_right hu _)) _) _
  have hb : X^3 ∣ P*(P^2+3*(C m*P+2*Q)^2) := by
    simpa only [E,cubic,add_sub_cancel_left] using dvd_sub hd ha
  have cp : IsCoprime X (P^2+3*(C m*P+2*Q)^2) :=
    ICN.Thue.x_coprime_of_eval (by simp [hp0,hq0])
  have hp3 := natDegree_le_of_dvd (cp.pow_left.dvd_of_dvd_mul_right hb) hpn
  rw [natDegree_X_pow] at hp3
  obtain ⟨R,r,hr⟩ := strip hp0 hq0 (by omega) he
  have hz : X^(3*d-1+1) ∣ E l m P Q := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*d),he]
    exact dvd_mul_left _ _
  have hi := (order_bound hp hq.le (by omega) hp0 hq0 hz).2 hq
  have hnR : R≠0 := fun e => hr (by rw [e,eval_zero])
  have hm : P.natDegree=3+R.natDegree := by
    rw [r,natDegree_mul (pow_ne_zero _ X_ne_zero) hnR,natDegree_X_pow]
  have hr0 := small_divisor hn hr (by omega)
    (divisor_of_monomial he (show R ∣ P by rw [r]; exact dvd_mul_left _ _))
  have hd3 : d=3 := by omega
  subst d
  have hq' : Q=C (Q.eval 0)+C (Q.coeff 1)*X+C (Q.coeff 2)*X^2 := by
    simpa [Finset.sum_range_succ,coeff_zero_eq_eval_zero] using
      Q.as_sum_range_C_mul_X_pow' hq
  rw [r,eq_C_of_natDegree_eq_zero hr0] at he
  obtain ⟨hl,hm',hn'⟩ := last_row hq0 hq' he
  exact ⟨rfl,hl,hm',R.coeff 0/2,by linear_combination hn'/4⟩

#print axioms degree_E
#print axioms top
#print axioms monomial

end
end Flux

end ThreeCubesResearch.QC
