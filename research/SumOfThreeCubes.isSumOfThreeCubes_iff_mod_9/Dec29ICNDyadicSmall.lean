import Dec29ICNDyadicRegular

/-! The low-degree obstruction when a linear term remains at weight one. -/
namespace ThreeCubesResearch.ICN.Dyadic
open Polynomial

private theorem t : (2:P)=0 := by simpa using CharP.cast_eq_zero P 2
private theorem sd (p:P) : derivative (p^2)=0 := by
  rw [derivative_pow,CharP.cast_eq_zero K 2];simp
private theorem cd (p:P) : derivative (p^3)=p^2*derivative p := by
  rw [derivative_pow]
  norm_num
  rw [show C (3:K)=1 by rw [map_ofNat];linear_combination t,one_mul]
  exact Or.inl rfl

theorem face_small {r q:P} {a b c:K}
    (h : X*(r^2+r+q^3+C a+C c*X)+r+C b=0)
    (rd : r.natDegree ≤ 5) (qd : q.natDegree ≤ 3) :
    r.natDegree=0 ∧ q.natDegree=0 ∧ c=0 := by
  have e : X*r^2= -((X+1)*r+X*(q^3+C a+C c*X)+C b) := by linear_combination h
  have a1 := natDegree_add_le ((X+1)*r+X*(q^3+C a+C c*X)) (C b)
  have a2 := natDegree_add_le ((X+1)*r) (X*(q^3+C a+C c*X))
  have a3 := natDegree_mul_le (p:=X+1) (q:=r)
  have a4 := natDegree_mul_le (p:=X) (q:=q^3+C a+C c*X)
  have a5 := natDegree_add_le (q^3+C a) (C c*X)
  have a6 := natDegree_add_le (q^3) (C a)
  have a7 := natDegree_C_mul_le c X
  rw [natDegree_C] at a1
  rw [show ((X+1):P).natDegree=1 by simpa using natDegree_X_add_C (1:K)] at a3
  rw [natDegree_X] at a4 a7
  rw [natDegree_C,natDegree_pow] at a6
  have b1 : 2*r.natDegree ≤ 3*q.natDegree := by
    by_cases z : r=0
    · simp [z]
    have k:=congrArg natDegree e
    rw [natDegree_X_mul (pow_ne_zero _ z),natDegree_pow,natDegree_neg] at k
    omega
  have j:=congrArg (fun p:P => derivative p) h
  simp only [map_add,derivative_mul,derivative_C,derivative_X,sd,cd,zero_mul,one_mul,
    mul_one,zero_add,add_zero,map_zero] at j
  have dd : X^2*q^2*derivative q=r+C b-X*(X+1)*derivative r-C c*X^2 := by
    linear_combination X*j-h
  have b2 := natDegree_sub_le (r+C b-X*(X+1)*derivative r) (C c*X^2)
  have b3 := natDegree_sub_le (r+C b) (X*(X+1)*derivative r)
  have b4 := natDegree_add_le r (C b)
  have b5 := natDegree_mul_le (p:=X*(X+1)) (q:=derivative r)
  have b6 := natDegree_C_mul_le c (X^2)
  have xn : (X+1:P)≠0 := by simpa using X_add_C_ne_zero (1:K)
  have dx : (X*(X+1):P).natDegree=2 := by
    rw [natDegree_X_mul xn,show ((X+1):P).natDegree=1 by simpa using natDegree_X_add_C (1:K)]
  rw [natDegree_C] at b4
  rw [dx] at b5
  rw [natDegree_pow,natDegree_X] at b6
  have b7 : (derivative r).natDegree ≤ r.natDegree := by
    by_cases d : r.natDegree=0
    · rw [derivative_of_natDegree_zero d,natDegree_zero];omega
    exact (natDegree_derivative_lt d).le
  have dq : derivative q=0 := by
    by_contra dn
    have na : q≠0 := by intro z;rw [z,map_zero] at dn;contradiction
    have k:=congrArg natDegree dd
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ na)) dn,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ na),natDegree_pow,natDegree_pow,
      natDegree_X] at k
    have d : q.natDegree≠0 := fun eq => dn (derivative_of_natDegree_zero eq)
    omega
  obtain ⟨u,eq⟩:=square dq
  have de:=congrArg natDegree eq
  rw [natDegree_pow] at de
  have dr : r.natDegree≤2 := by
    by_contra bad
    have w : (derivative r).coeff 2 ≠ 0 := by
      rw [coeff_derivative,←Nat.cast_succ]
      have rr : r.natDegree=3 := by omega
      change r.coeff 3*(↑(3:ℕ):K)≠0
      have rn : r≠0 := by intro z;rw [z,natDegree_zero] at rr;omega
      have rc := leadingCoeff_ne_zero.mpr rn
      rw [leadingCoeff,rr] at rc
      exact mul_ne_zero rc (by decide +kernel)
    have d2:=le_natDegree_of_ne_zero w
    have dn : derivative r≠0 := by intro z;rw [z,coeff_zero] at w;contradiction
    have t1 : X*(X+1)*derivative r = r+C b-C c*X^2 := by
      rw [dq,mul_zero] at dd
      linear_combination dd
    have t2:=congrArg natDegree t1
    rw [natDegree_mul (mul_ne_zero X_ne_zero xn) dn,dx] at t2
    have t3:=natDegree_sub_le (r+C b) (C c*X^2)
    omega
  have q0 : q.natDegree=0 := by
    by_contra bad
    have qn : q≠0 := fun z=> bad (by rw [z,natDegree_zero])
    have t1 : X*q^3= -(X*(r^2+r+C a+C c*X)+r+C b) := by linear_combination h
    have t2:=congrArg natDegree t1
    rw [natDegree_X_mul (pow_ne_zero _ qn),natDegree_pow,natDegree_neg] at t2
    have z1:=natDegree_add_le (X*(r^2+r+C a+C c*X)+r) (C b)
    have z2:=natDegree_add_le (X*(r^2+r+C a+C c*X)) r
    have z3:=natDegree_mul_le (p:=X) (q:=r^2+r+C a+C c*X)
    have z4:=natDegree_add_le (r^2+r+C a) (C c*X)
    have z5:=natDegree_add_le (r^2+r) (C a)
    have z6:=natDegree_add_le (r^2) r
    rw [natDegree_C] at z1 z5
    rw [natDegree_X] at z3
    rw [natDegree_pow] at z6
    omega
  have r0 : r.natDegree=0 := by omega
  have v := congrArg (fun p:P=>derivative p) j
  simp only [map_add,derivative_mul,derivative_X,derivative_C,sd,cd,dq,
    derivative_of_natDegree_zero r0,zero_mul,mul_zero,one_mul,mul_one,zero_add,
    add_zero,map_zero] at v
  have u0 : X^2*C c = -(X*(r^2+r+q^3+C a)+r+C b) := by linear_combination h
  refine ⟨r0,q0,?_⟩
  by_contra bad
  have cnn : C c≠(0:P) := C_ne_zero.mpr bad
  have x:=congrArg natDegree u0
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) cnn,natDegree_pow,natDegree_X,
    natDegree_C,natDegree_neg] at x
  have z1:=natDegree_add_le (X*(r^2+r+q^3+C a)+r) (C b)
  have z2:=natDegree_add_le (X*(r^2+r+q^3+C a)) r
  have z3:=natDegree_mul_le (p:=X) (q:=r^2+r+q^3+C a)
  have z4:=natDegree_add_le (r^2+r+q^3) (C a)
  have z5:=natDegree_add_le (r^2+r) (q^3)
  have z6:=natDegree_add_le (r^2) r
  rw [natDegree_C] at z1 z4
  rw [natDegree_X] at z3
  rw [natDegree_pow] at z5 z6
  omega

#print axioms face_small
end ThreeCubesResearch.ICN.Dyadic
