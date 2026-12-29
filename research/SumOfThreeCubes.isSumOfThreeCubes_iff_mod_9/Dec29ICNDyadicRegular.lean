import Dec29ICNDyadicFace

/-! Good reduction on the two sides of the critical dyadic disc. -/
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

theorem good (r q:P) (a b : K)
    (h : r^2+r+q^3=C a+C b*X) :
    r.natDegree=0 ∧ q.natDegree=0 ∧ b=0 := by
  by_cases qd : q.natDegree=0
  · have rd : r.natDegree=0 := by
      by_contra z
      have e : r^2+r=C a+C b*X-q^3 := by linear_combination h
      have eq := congrArg natDegree e
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),
          natDegree_pow] at eq
      have u:=natDegree_sub_le (C a+C b*X) (q^3)
      have w:=natDegree_add_le (C a) (C b*X)
      have v:=natDegree_C_mul_le b X
      rw [natDegree_pow,qd] at u
      rw [natDegree_C] at w
      rw [natDegree_X] at v
      omega
    have e:=congrArg (fun p:P => derivative p) h
    simp only [map_add,sd,cd,derivative_C,derivative_mul,derivative_X,
      derivative_of_natDegree_zero rd,derivative_of_natDegree_zero qd,zero_add,add_zero,
      zero_mul,mul_one,mul_zero] at e
    exact ⟨rd,qd,C_injective (by rw [e.symm,C_0])⟩
  have qn : q≠0 := fun e => qd (by rw [e,natDegree_zero])
  have deg : 2*r.natDegree ≤ 3*q.natDegree := by
    by_cases d : r.natDegree=0
    · omega
    have e : r^2+r=C a+C b*X-q^3 := by linear_combination h
    have eq := congrArg natDegree e
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),
        natDegree_pow] at eq
    have u:=natDegree_sub_le (C a+C b*X) (q^3)
    have w:=natDegree_add_le (C a) (C b*X)
    have v:=natDegree_C_mul_le b X
    rw [natDegree_pow] at u
    rw [natDegree_C] at w
    rw [natDegree_X] at v
    omega
  have e:=congrArg (fun p:P => derivative p) h
  simp only [map_add,sd,cd,derivative_C,derivative_mul,derivative_X,
      zero_add,zero_mul,mul_one] at e
  have dq : derivative q=0 := by
    by_contra z
    have g : q^2*derivative q=C b-derivative r := by linear_combination e
    have w:=congrArg natDegree g
    rw [natDegree_mul (pow_ne_zero _ qn) z,natDegree_pow] at w
    have q1:=natDegree_sub_le (C b) (derivative r)
    rw [natDegree_C] at q1
    have q2 : (derivative r).natDegree ≤ r.natDegree := by
      by_cases rh : r.natDegree=0
      · rw [derivative_of_natDegree_zero rh,natDegree_zero];omega
      exact (natDegree_derivative_lt rh).le
    omega
  rw [dq,mul_zero,add_zero] at e
  obtain ⟨u,hu⟩:=square dq
  obtain ⟨v,hv⟩:=square (show derivative (r+C b*X)=0 by
    rw [map_add,derivative_mul,derivative_C,derivative_X,e,zero_mul,zero_add,mul_one,
      CharTwo.add_self_eq_zero])
  have rec_eq : v^2+v+u^3=C a+C b*X := by
    apply (show Function.Injective (fun p:P => p^2) by
      intro p q e
      apply sub_eq_zero.mp
      apply eq_zero_of_pow_eq_zero (n:=2)
      rw [sub_pow_expChar]
      exact sub_eq_zero.mpr e)
    simp only [add_pow_expChar,←hv,mul_pow]
    have fix (i:K) : (C i:P)^2=C i := by
      rw [←map_pow,(show ∀ i:K, i^2=i by decide +kernel) i]
    rw [fix,fix]
    rw [hu] at h
    linear_combination h+C b*X*t
  have sz := congrArg natDegree hu
  rw [natDegree_pow] at sz
  have z := (good v u a b rec_eq).2.1
  omega
termination_by q.natDegree
decreasing_by simp only [natDegree_pow] at *; omega

theorem shifted_identity {R:Type*} [CommRing R] (s r u : R) :
    (1+s*r)^3+(s-(1+s*r))^3+(s*u)^3 =
      3*s+3*(2*r-1)*s^2+(3*r^2-3*r+1+u^3)*s^3 := by ring

#print axioms good
#print axioms shifted_identity
end ThreeCubesResearch.ICN.Dyadic
