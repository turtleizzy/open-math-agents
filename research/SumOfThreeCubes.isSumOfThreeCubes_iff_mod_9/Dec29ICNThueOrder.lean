import Mathlib

/-! A differential determinant for Padé approximation to the roots of r³ - r + u = 0. -/
namespace ThreeCubesResearch.ICN.Thue
open Polynomial
noncomputable section
abbrev Poly := ℚ[X]

def D : Poly := 4 - 27*X^2
def Err (P Q : Poly) : Poly := P^3 - P*Q^2 + X*Q^3
def W (P Q : Poly) : Poly :=
  D*(derivative P*Q-P*derivative Q) + 9*X*P*Q - 4*Q^2 + 6*P^2

lemma coprime_of_eval {s : ℚ} {P : Poly} (h : P.eval s ≠ 0) :
    IsCoprime (X-C s) P := by
  obtain ⟨B,hB⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=s)
  refine ⟨-(C (P.eval s)⁻¹)*B,C (P.eval s)⁻¹,?_⟩
  calc
    _ = C (P.eval s)⁻¹*(P-(X-C s)*B) := by ring
    _ = 1 := by rw [← hB,sub_sub_cancel,←map_mul,inv_mul_cancel₀ h,map_one]

lemma x_coprime_of_eval {P : Poly} (h : P.eval 0 ≠ 0) : IsCoprime X P := by
  simpa only [map_zero,sub_zero] using coprime_of_eval h

lemma raise {s : ℚ} {k : ℕ} {B E : Poly} (hn : B.eval s ≠ 0)
    (he : (X-C s)^(k+1) ∣ E) (hd : (X-C s)^(k+1) ∣ B*derivative E) :
    (X-C s)^(k+2) ∣ E := by
  obtain ⟨A,ha⟩ := he
  rw [ha,derivative_mul,derivative_pow,Nat.succ_sub_one,derivative_sub,
    derivative_X,derivative_C,sub_zero,mul_one,map_natCast,Nat.cast_add,Nat.cast_one] at hd
  obtain ⟨U,hu⟩ := hd
  have aux : B*((k+1:Poly)*A+(X-C s)*derivative A)=(X-C s)*U := by
    apply mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero s))
    simp only [pow_succ] at hu
    linear_combination hu
  have hv := congrArg (Polynomial.eval s) aux
  simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,eval_add,eval_one,
    eval_natCast,add_zero] at hv
  have nk : (k:ℚ)+1 ≠ 0 := by positivity
  have va : A.eval s = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hn)).resolve_left nk
  obtain ⟨L,hl⟩ := dvd_iff_isRoot.mpr (show A.IsRoot s from va)
  exact ⟨L,by rw [ha,hl,pow_succ _ (k+1),mul_assoc]⟩

theorem err_ne {P Q : Poly} (hq : Q ≠ 0) : Err P Q ≠ 0 := by
  intro h
  have e : P^3 = P*Q^2 - X*Q^3 := by unfold Err at h; linear_combination h
  by_cases lp : P.natDegree ≤ Q.natDegree
  · have hd : (P*Q^2).natDegree < (X*Q^3).natDegree := by
      rw [natDegree_mul X_ne_zero (pow_ne_zero _ hq),natDegree_X,natDegree_pow]
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow]
      omega
    have k := congrArg natDegree e
    rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt hd,
      natDegree_mul X_ne_zero (pow_ne_zero _ hq),natDegree_X,natDegree_pow] at k
    omega
  · have hd : (P^3).natDegree ≤ max (P*Q^2).natDegree (X*Q^3).natDegree := by
      rw [e]
      exact natDegree_sub_le _ _
    have h1 := natDegree_mul_le (p:=P) (q:=Q^2)
    have h2 := natDegree_mul_le (p:=X) (q:=Q^3)
    rw [natDegree_pow] at hd h1
    rw [natDegree_X,natDegree_pow] at h2
    omega

theorem wronskian (P Q : Poly) :
    D*Q*derivative (Err P Q) - (3*D*derivative Q-9*(2*P+3*X*Q))*Err P Q =
      (3*P^2-Q^2)*W P Q := by
  unfold Err D W
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,map_natCast]
  unfold D
  norm_num
  ring

lemma eval_D : D.eval 0 ≠ 0 := by norm_num [D]

theorem W_ne {P Q : Poly} (hq : Q.eval 0 ≠ 0) (he : X ∣ Err P Q) : W P Q ≠ 0 := by
  intro h
  have hn : (D*Q).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero eval_D hq
  have all : ∀ k : ℕ, X^(k+1) ∣ Err P Q := by
    intro k
    induction k with
    | zero => simpa using he
    | succ k ih =>
      have hd : X^(k+1) ∣ D*Q*derivative (Err P Q) := by
        rw [sub_eq_zero.mp (show D*Q*derivative (Err P Q) -
          (3*D*derivative Q-9*(2*P+3*X*Q))*Err P Q = 0 by rw [wronskian P Q,h,mul_zero])]
        exact dvd_mul_of_dvd_right ih _
      simpa only [map_zero,sub_zero] using raise (s:=0) (k:=k) (E:=Err P Q) hn
        (by simpa only [map_zero,sub_zero] using ih) (by simpa only [map_zero,sub_zero] using hd)
  have qn : Q ≠ 0 := by intro hq'; rw [hq',eval_zero] at hq; contradiction
  have bad := natDegree_le_of_dvd (all (Err P Q).natDegree) (err_ne qn)
  rw [natDegree_X_pow] at bad
  omega

lemma simple {P Q : Poly} (hq : Q.eval 0 ≠ 0) (he : X ∣ Err P Q) :
    (3*P^2-Q^2).eval 0 ≠ 0 := by
  have ze : (Err P Q).eval 0 = 0 := by
    obtain ⟨R,hR⟩ := he
    rw [hR,eval_mul,eval_X,zero_mul]
  unfold Err at ze
  simp only [eval_add,eval_sub,eval_mul,eval_X,eval_pow,zero_mul,add_zero] at ze
  simp only [eval_sub,eval_mul,eval_ofNat,eval_pow]
  have h1 : P.eval 0*((P.eval 0)^2-(Q.eval 0)^2) = 0 := by linear_combination ze
  rcases mul_eq_zero.mp h1 with h|h
  · simp [h,hq]
  · nlinarith [sq_pos_of_ne_zero hq]

theorem W_dvd {P Q : Poly} {l : ℕ} (hq : Q.eval 0 ≠ 0)
    (he : X^(l+1) ∣ Err P Q) : X^l ∣ W P Q := by
  have hx : X ∣ Err P Q := dvd_trans (dvd_pow_self X (by omega : l+1≠0)) he
  apply (x_coprime_of_eval (simple hq hx)).pow_left.dvd_of_dvd_mul_left
  rw [← wronskian]
  have hd : X^l ∣ derivative (Err P Q) := by
    obtain ⟨A,hA⟩ := he
    rw [hA,derivative_mul,derivative_pow,Nat.succ_sub_one,derivative_X]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _)
  exact dvd_sub (dvd_mul_of_dvd_right hd _)
    (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega)) he) _)

#print axioms err_ne
#print axioms W_ne
#print axioms W_dvd
end
end ThreeCubesResearch.ICN.Thue
