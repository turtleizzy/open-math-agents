import Dec29ICNDyadicDescent

/-! No nonconstant polynomial solution to the dyadic transition equation. -/
namespace ThreeCubesResearch.ICN.Dyadic
open Polynomial

private theorem t : (2:P)=0 := by simpa using CharP.cast_eq_zero P 2
private theorem sd (p:P) : derivative (p^2)=0 := by
  rw [derivative_pow,CharP.cast_eq_zero K 2];simp

theorem estimate {r q:P} {a b:K}
    (h : X*(r^2+r+q^3+C a)+r+C b=0) :
    2*r.natDegree ≤ 3*q.natDegree := by
  by_cases rz : r=0
  · simp [rz]
  have e : X*r^2= -((X+1)*r+X*(q^3+C a)+C b) := by linear_combination h
  have x := congrArg natDegree e
  rw [natDegree_X_mul (pow_ne_zero _ rz),natDegree_pow,natDegree_neg] at x
  have a1 := natDegree_add_le ((X+1)*r+X*(q^3+C a)) (C b)
  have a2 := natDegree_add_le ((X+1)*r) (X*(q^3+C a))
  have a3 := natDegree_mul_le (p:=X+1) (q:=r)
  have a4 := natDegree_mul_le (p:=X) (q:=q^3+C a)
  have a5 := natDegree_add_le (q^3) (C a)
  rw [natDegree_C] at a1
  rw [show ((X+1):P).natDegree=1 by simpa using natDegree_X_add_C (1:K)] at a3
  rw [natDegree_X] at a4
  rw [natDegree_C,natDegree_pow] at a5
  omega

theorem cubic_sq {r q:P} {a b:K}
    (h : X*(r^2+r+q^3+C a)+r+C b=0) :
    ∃u:P, q=u^2 := by
  apply square
  by_contra qn
  have na : q≠0 := by intro z;rw [z,map_zero] at qn;contradiction
  have e := congrArg (fun p:P => derivative p) h
  simp only [map_add,map_zero,derivative_C,derivative_mul,sd,derivative_X,
    one_mul,zero_add,add_zero] at e
  rw [derivative_pow] at e
  norm_num at e
  rw [show C (3:K)=1 by rw [map_ofNat];linear_combination t,one_mul] at e
  have dd : X^2*q^2*derivative q=r+C b-(X^2+X)*derivative r := by
    linear_combination X*e-h
  have k := congrArg natDegree dd
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ na)) qn,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ na),natDegree_pow,natDegree_pow,
    natDegree_X] at k
  have j := estimate h
  have a1:=natDegree_sub_le (r+C b) ((X^2+X)*derivative r)
  have a2:=natDegree_add_le r (C b)
  have a3:=natDegree_mul_le (p:=X^2+X) (q:=derivative r)
  have a4:=natDegree_add_le ((X:P)^2) X
  have a5 : (derivative r).natDegree ≤ r.natDegree := by
    by_cases d : r.natDegree=0
    · rw [derivative_of_natDegree_zero d,natDegree_zero];omega
    exact (natDegree_derivative_lt d).le
  have a6 : q.natDegree ≠ 0 := fun eq => qn (derivative_of_natDegree_zero eq)
  rw [natDegree_C] at a2
  rw [natDegree_pow,natDegree_X] at a4
  omega

theorem contract_face {r u:P} {a b:K}
    (h : X*(r^2+r+(u^2)^3+C a)+r+C b=0) :
    ∃y:P, (X+1)*(y^2+y)=X*(u^3+C a) := by
  let A:=X*(r+C a+C b+u^3)
  have fix (i:K) : (C i:P)^2=C i := by
    rw [←map_pow,(show ∀ i:K, i^2=i by decide +kernel) i]
  have e : A^2+(X+1)*A=X*(X+1)*(u^3+C a) := by
    dsimp [A]
    rw [mul_pow,add_pow_expChar,add_pow_expChar,add_pow_expChar,fix,fix]
    linear_combination X*h+X^2*C b*t
  have dv : X+1 ∣ A := by
    rw [←C_1,←CharTwo.sub_eq_add,dvd_iff_isRoot]
    have w := congrArg (fun p : P => eval 1 p) e
    simp only [eval_add,eval_mul,eval_one,eval_X,eval_C,eval_pow,CharTwo.add_self_eq_zero,
      zero_mul,mul_zero,add_zero] at w
    exact eq_zero_of_pow_eq_zero w
  obtain ⟨y,hy⟩ := dv
  refine ⟨y,?_⟩
  have xn : (X+1:P)≠0 := by simpa using X_add_C_ne_zero (1:K)
  apply mul_left_cancel₀ xn
  rw [hy] at e
  linear_combination e

theorem face {r q:P} {a b:K}
    (h : X*(r^2+r+q^3+C a)+r+C b=0) :
    r.natDegree=0 ∧ q.natDegree=0 := by
  have j:=estimate h
  obtain ⟨u,hq⟩:=cubic_sq h
  rw [hq] at h
  obtain ⟨y,f⟩ := contract_face h
  have d := obstruction u y X a natDegree_X derivative_X f
  have z : q.natDegree=0 := by rw [hq,natDegree_pow,d,mul_zero]
  exact ⟨by omega,z⟩

#print axioms estimate
#print axioms cubic_sq
#print axioms contract_face
#print axioms face
end ThreeCubesResearch.ICN.Dyadic
