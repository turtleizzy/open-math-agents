import Mathlib

/-! Matrix identities at a singular point of a split Hessian. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix

abbrev I := Fin 3
abbrev V (R : Type*) := I → R
abbrev M (R : Type*) := Matrix I I R

set_option maxHeartbeats 1500000

private theorem remove_two {A : M ℤ} (h : A+A=0) : A=0 := by
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [Matrix.add_apply,Matrix.zero_apply] at he ⊢
  omega

private theorem adj_add_sub (A B : M ℤ) :
    (A+B).adjugate+(A-B).adjugate=A.adjugate+A.adjugate+(B.adjugate+B.adjugate) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three,Matrix.add_apply,Matrix.sub_apply] <;> ring

theorem squeeze_adj (A B : M ℤ) (hA : A.det=0) (hB : B.det=0)
    (h₁ : (A+B).det=0) (h₂ : (A-B).det=0) :
    A.adjugate*B*A.adjugate=0 := by
  have h₃ : (A+B).adjugate*B*A.adjugate=0 := by
    have h := congrArg (fun x : M ℤ => x*A.adjugate) (adjugate_mul (A+B))
    simpa [mul_assoc,add_mul,mul_adjugate,hA,h₁] using h
  have h₄ : (A-B).adjugate*B*A.adjugate=0 := by
    have h := congrArg (fun x : M ℤ => x*A.adjugate) (adjugate_mul (A-B))
    simpa [mul_assoc,sub_mul,mul_adjugate,hA,h₂] using h
  have h := congrArg (fun x : M ℤ => x*B*A.adjugate) (adj_add_sub A B)
  apply remove_two
  simpa [add_mul,h₃,h₄,adjugate_mul,hB] using h.symm

private theorem det_reflect (P : M ℤ) :
    (1-P).det = 1-P.trace+P.adjugate.trace-P.det := by
  simp [det_fin_three,adjugate_fin_three,Matrix.trace,Fin.sum_univ_succ]
  ring

private theorem adj_formula (P : M ℤ) :
    P.adjugate=P*P-P.trace • P+P.adjugate.trace • (1:M ℤ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem projection (P : M ℤ) (ha : P.adjugate=0) (hd : P.det=0)
    (hc : (1-P).det=0) : P*P=P := by
  have h : 1-P.trace=0 := by simpa [det_reflect,ha,hd] using hc
  have ht : P.trace=1 := by omega
  have hq := adj_formula P
  rw [ha,ht,Matrix.trace_zero,zero_smul,one_smul,add_zero] at hq
  exact sub_eq_zero.mp hq.symm

theorem orthogonal (P Q R : M ℤ) (hp : P*P=P) (hq : Q*Q=Q)
    (hr : R*R=R) (hs : P+Q+R=1) : P*Q=0 := by
  have hR : R = 1-(P+Q) := by rw [← hs]; abel
  have h : P*Q+Q*P=0 := by
    rw [hR] at hr
    calc
      _ = (1-(P+Q))*(1-(P+Q)) - (1-(P+Q)) - (P*P-P) - (Q*Q-Q) := by noncomm_ring
      _ = 0 := by rw [hr,hp,hq]; abel
  have h₁ := congrArg (fun a : M ℤ => P*a) h
  have h₂ := congrArg (fun a : M ℤ => a*P) h
  change P*(P*Q+Q*P)=P*0 at h₁
  change (P*Q+Q*P)*P=0*P at h₂
  rw [mul_add,← mul_assoc,hp,← mul_assoc,mul_zero] at h₁
  rw [add_mul,mul_assoc Q,hp,zero_mul] at h₂
  have e : P*Q=Q*P := add_right_cancel (h₁.trans ((add_comm _ _).trans h₂).symm)
  rw [← e] at h
  exact remove_two h

#print axioms squeeze_adj
#print axioms projection
#print axioms orthogonal
end ThreeCubesResearch.ICN.Hessian
