import Dec29ICNThueOrder

/-! The order bound and its stronger form for a defective denominator. -/
namespace ThreeCubesResearch.ICN.Thue
open Polynomial

private lemma d_bound : D.natDegree ≤ 2 := by
  unfold D
  have h := natDegree_mul_le (p:=(27:Poly)) (q:=X^2)
  rw [natDegree_ofNat,natDegree_pow,natDegree_X] at h
  apply le_trans (natDegree_sub_le _ _)
  rw [natDegree_ofNat]
  omega

private lemma cross_bound {P Q : Poly} {k : ℕ}
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k) :
    (D*(derivative P*Q-P*derivative Q)).natDegree ≤ 2*k+1 := by
  by_cases hz : k=0
  · have eP : derivative P=0 := by
      by_contra h
      have z := derivative_ne_zero.mp h
      omega
    have eQ : derivative Q=0 := by
      by_contra h
      have z := derivative_ne_zero.mp h
      omega
    simp [eP,eQ]
  have h := natDegree_mul_le (p:=derivative P) (q:=Q)
  have h' := natDegree_mul_le (p:=P) (q:=derivative Q)
  rw [natDegree_derivative] at h h'
  apply le_trans natDegree_mul_le
  have := natDegree_sub_le (derivative P*Q) (P*derivative Q)
  have := d_bound
  omega

private lemma cross_short {P Q : Poly} {k : ℕ}
    (hp : P.natDegree ≤ k) (hq : Q.natDegree < k) :
    (D*(derivative P*Q-P*derivative Q)).natDegree ≤ 2*k := by
  have h := natDegree_mul_le (p:=derivative P) (q:=Q)
  rw [natDegree_derivative] at h
  have h' : (P*derivative Q).natDegree ≤ 2*k-2 := by
    by_cases hz : Q.natDegree = 0
    · have eQ : derivative Q=0 := by
        by_contra ht
        exact derivative_ne_zero.mp ht hz
      simp [eQ]
    apply le_trans natDegree_mul_le
    rw [natDegree_derivative]
    omega
  apply le_trans natDegree_mul_le
  have := natDegree_sub_le (derivative P*Q) (P*derivative Q)
  have := d_bound
  omega

private lemma deg_main {P Q : Poly} {k : ℕ}
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k) :
    (W P Q).natDegree ≤ max (2*k) (max
      (D*(derivative P*Q-P*derivative Q)).natDegree (1+P.natDegree+Q.natDegree)) := by
  have h6 := natDegree_mul_le (p:=(6:Poly)) (q:=P^2)
  have h4 := natDegree_mul_le (p:=(4:Poly)) (q:=Q^2)
  have h9 := natDegree_mul_le (p:=(9:Poly)) (q:=X)
  rw [natDegree_ofNat,natDegree_pow] at h6 h4
  rw [natDegree_ofNat,natDegree_X] at h9
  have h9p := natDegree_mul_le (p:=9*X) (q:=P)
  have h9q := natDegree_mul_le (p:=9*X*P) (q:=Q)
  unfold W
  apply le_trans (natDegree_add_le _ _)
  apply max_le
  · apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · apply le_trans (natDegree_add_le _ _)
      omega
    · omega
  · omega

theorem degree_W {P Q : Poly} {k : ℕ}
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k) :
    (W P Q).natDegree ≤ 2*k+1 := by
  have h := deg_main hp hq
  have := cross_bound hp hq
  omega

theorem degree_W_short {P Q : Poly} {k : ℕ}
    (hp : P.natDegree ≤ k) (hq : Q.natDegree < k) :
    (W P Q).natDegree ≤ 2*k := by
  have h := deg_main hp hq.le
  have := cross_short hp hq
  omega

theorem order_bound {P Q : Poly} {k l : ℕ}
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k) (hn : Q.eval 0 ≠ 0)
    (he : X^(l+1) ∣ Err P Q) :
    l+1 ≤ 2*k+2 ∧ (Q.natDegree < k → l+1 ≤ 2*k+1) := by
  have hx : X ∣ Err P Q := dvd_trans (dvd_pow_self X (by omega : l+1≠0)) he
  have b := natDegree_le_of_dvd (W_dvd hn he) (W_ne hn hx)
  rw [natDegree_X_pow] at b
  have h := degree_W hp hq
  refine ⟨by omega, fun sq => ?_⟩
  have := degree_W_short hp sq
  omega

#print axioms degree_W
#print axioms degree_W_short
#print axioms order_bound
end ThreeCubesResearch.ICN.Thue
