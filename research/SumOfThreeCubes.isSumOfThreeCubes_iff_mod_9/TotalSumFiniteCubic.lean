import PairSumFibers

/-! An elementary finite-field estimate for finding affine points on a
Weierstrass cubic. No Hasse bound or separability hypothesis is used. -/
namespace ThreeCubesResearch.TotalSumFiniteCubic
open Polynomial

private theorem quotient {p m : ℕ} [Fact p.Prime] (hp : p=2*m+1) (hm : 5≤ m)
    (f : (ZMod p)[X]) (deg : f.natDegree=3)
    (euler : ∀ a : (ZMod p)ˣ, (f.eval (a:ZMod p))^m= -1) :
    ∃ Q : (ZMod p)[X], f^m+1=(X^(2*m)-1)*Q ∧ Q.natDegree=m := by
  let F := f^m+1
  let J : (ZMod p)[X] := X^(2*m)-1
  have dJ : J.natDegree=2*m := by unfold J;rw [←C_1,natDegree_sub_C,natDegree_X_pow]
  have dF : F.natDegree=3*m := by unfold F;rw [←C_1,natDegree_add_C,natDegree_pow,deg];omega
  have root (u : (ZMod p)ˣ) : J.eval (u:ZMod p)=0 := by
    have pow := ZMod.pow_card_sub_one_eq_one u.ne_zero
    have d : p-1=2*m := by omega
    simpa [J,d] using sub_eq_zero.mpr pow
  have rem0 : F%J=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Units.val_injective
    · intro u
      have E:=congrArg (fun P : (ZMod p)[X] => P.eval (u:ZMod p)) (EuclideanDomain.div_add_mod F J)
      simp only [eval_add,eval_mul,root,zero_mul,zero_add] at E
      simpa [F,euler u] using E
    · have card : Fintype.card (ZMod p)ˣ=p-1 := by simp [Nat.totient_prime (Fact.out : p.Prime)]
      rw [card]
      have := natDegree_mod_lt F (q:=J) (by rw [dJ];omega)
      omega
  let Q := F/J
  have H : F=J*Q := by simpa [Q,rem0] using (EuclideanDomain.div_add_mod F J).symm
  have nz : F≠0 := by intro h;rw [h] at dF;simp at dF;omega
  have jq : J≠0 ∧ Q≠0 := mul_ne_zero_iff.mp (H ▸ nz)
  rw [H,natDegree_mul jq.1 jq.2,dJ] at dF
  exact ⟨Q,H,by omega⟩

private theorem gap {p m : ℕ} [Fact p.Prime] (hp : p=2*m+1) (hm : 5≤ m)
    (f Q : (ZMod p)[X]) (df : f.natDegree=3) (dq : Q.natDegree=m)
    (H : f^m+1=(X^(2*m)-1)*Q) : False := by
  let u : (ZMod p)[X] := C (m:ZMod p)
  let v : (ZMod p)[X] := C ((2*m:ℕ):ZMod p)
  have D := congrArg Polynomial.derivative H
  simp only [derivative_add,derivative_one,add_zero,derivative_mul,derivative_sub,sub_zero,
    derivative_pow,derivative_X,mul_one] at D
  have fp : f^m=(X^(2*m)-1)*Q-1 := by linear_combination H
  have pow : f*f^(m-1)=f^m := by rw [←pow_succ',show m-1+1=m by omega]
  have xp : X^(2*m-1)*X=(X^(2*m):(ZMod p)[X]) := by rw [←pow_succ,show 2*m-1+1=2*m by omega]
  have E : f*Q.derivative-u*f.derivative*(Q+1) =
      X^(2*m-1)*(v*f*Q+X*(f*Q.derivative-u*f.derivative*Q)) := by
    have Ds : u*f^(m-1)*f.derivative=v*X^(2*m-1)*Q+(X^(2*m)-1)*Q.derivative := by
      exact D
    linear_combination f*Ds-u*f.derivative*(pow.trans fp)+
      (u*f.derivative*Q-f*Q.derivative)*xp
  have atTop := congrArg (fun P : (ZMod p)[X] => P.coeff (m+2)) E
  simp only [coeff_sub,coeff_X_pow_mul',if_neg (show ¬2*m-1≤ m+2 by omega)] at atTop
  have fc : f.coeff 3=f.leadingCoeff := by rw [←df,coeff_natDegree]
  have qc : Q.coeff m=Q.leadingCoeff := by rw [←dq,coeff_natDegree]
  have one : (1:(ZMod p)[X]).coeff m=0 := by simp [coeff_one,show m≠0 by omega]
  have q1 : (Q+1).natDegree=m := by rw [←C_1,natDegree_add_C,dq]
  have t1 : (f*Q.derivative).coeff (m+2)=f.leadingCoeff*(Q.leadingCoeff*(m:ZMod p)) := by
    rw [show m+2=3+(m-1) by omega,coeff_mul_add_eq_of_natDegree_le (by omega) (by
      simpa [dq] using natDegree_derivative_le Q),coeff_derivative,
      ←Nat.cast_succ,show m-1+1=m by omega,fc,qc]
    rw [show (m-1).succ=m by omega]
  have t2 : (u*f.derivative*(Q+1)).coeff (m+2)=
      (m:ZMod p)*(f.leadingCoeff*3)*Q.leadingCoeff := by
    rw [mul_assoc,show m+2=2+m by omega,show u=C (m:ZMod p) by rfl,coeff_C_mul,
      coeff_mul_add_eq_of_natDegree_le (by simpa [df] using natDegree_derivative_le f)
        q1.le,coeff_derivative,coeff_add,one,add_zero,qc]
    change (m:ZMod p)*(f.coeff 3*(2+1)*Q.leadingCoeff)=_
    rw [fc];ring
  rw [t1,t2] at atTop
  have fn : f.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (by intro e;rw [e] at df;simp at df)
  have qn : Q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (by intro e;rw [e] at dq;simp at dq;omega)
  have mn : (m:ZMod p)≠0 := by
    intro e
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ((ZMod.natCast_eq_zero_iff m p).mp e)
  have two : (2:ZMod p)≠0 := by
    intro e
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff 2 p).mp e)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two mn) fn) qn)
    (by linear_combination -atTop)

theorem cubic_square {p : ℕ} [Fact p.Prime] (large : 11≤p) (f : (ZMod p)[X])
    (deg : f.natDegree=3) : ∃ x : ZMod p, x≠0 ∧ IsSquare (f.eval x) := by
  have prime : p.Prime := Fact.out
  have odd := prime.odd_of_ne_two (by omega)
  let m := p/2
  have hp : p=2*m+1 := by obtain ⟨t,ht⟩ := odd;dsimp [m];omega
  have hm : 5≤ m := by omega
  by_contra! bad
  have euler (u : (ZMod p)ˣ) : (f.eval (u:ZMod p))^m= -1 := by
    have nons := bad _ u.ne_zero
    have nz : f.eval (u:ZMod p)≠0 := fun h => nons (h ▸ IsSquare.zero)
    exact (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left
      (fun eq => nons ((ZMod.euler_criterion p nz).2 eq))
  obtain ⟨Q,h,q⟩ := quotient hp hm f deg euler
  exact gap hp hm f Q deg q h

end ThreeCubesResearch.TotalSumFiniteCubic
#print axioms ThreeCubesResearch.TotalSumFiniteCubic.cubic_square
