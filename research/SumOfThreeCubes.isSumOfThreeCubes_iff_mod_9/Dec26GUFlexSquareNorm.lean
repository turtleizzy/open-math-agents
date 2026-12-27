import Dec26GUFlexGcd

/-! The flex tangent can be chosen on a rational conic. Clearing the
two slopes gives an integral square norm and a linear relation. -/
namespace ThreeCubesResearch.GUFlex

structure Seed (A d b X Y : ℤ) : Prop where
  na : A≠0
  nx : X≠0
  nd : 0<d
  nb : 0<b
  ad : IsCoprime A d
  xb : IsCoprime X b
  gap : X^2+X*Y+Y^2=b^2*A^2

structure Hit (s x D A d b X Y R : ℤ) : Prop extends Seed A d b X Y where
  ratio : d*D=A*x
  multiple : s*X=d^2*R
  line : b*d*D+(2*X+Y)*x+R*A^2=0

private theorem conic (p q A : ℚ) (np : p≠0) (na : A≠0) (nt : p+2*q≠0) :
    ∃ U W : ℚ, U≠0 ∧ U^2+U*W+W^2=A^2 ∧ (2*U+W+A)*p+3*U*q=0 := by
  have h : 0<p^2+3*p*q+3*q^2 := by nlinarith [sq_pos_of_ne_zero np,sq_nonneg (p+2*q)]
  let L := p^2+3*p*q+3*q^2
  have hn : L≠0 := h.ne'
  refine ⟨-A*p*(p+2*q)/L,A*(p+q)*(p+3*q)/L,
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr na) np) nt) h.ne',?_,?_⟩
  all_goals field_simp [hn]; unfold L; ring

variable {s x D A d b X Y R : ℤ}

private theorem clear_conic (na : A≠0) (nd : 0<d) (ad : IsCoprime A d)
    {U W : ℚ} (nu : U≠0) (gap : U^2+U*W+W^2=A^2) :
    ∃ b X Y : ℤ, Seed A d b X Y ∧ (X:ℚ)=b*U ∧ (Y:ℚ)=b*W := by
  let X := U.num
  let b := (U.den:ℤ)
  have nb : 0<b := by unfold b; exact_mod_cast U.den_pos
  have hX : (X:ℚ)=b*U := by
    unfold X b
    rw [←Rat.mul_den_eq_num]
    push_cast
    ring
  have nx : X≠0 := by
    intro h
    exact (mul_ne_zero (show (b:ℚ)≠0 by exact_mod_cast nb.ne') nu)
      (by rw [←hX,h];simp)
  have e : ((b:ℚ)*W)^2+X*(b*W)+((X^2-b^2*A^2:ℤ):ℚ)=0 := by
    push_cast
    rw [hX]
    linear_combination (b:ℚ)^2*gap
  obtain ⟨Y,hY⟩ := monic e
  refine ⟨b,X,Y,⟨na,nx,nd,nb,ad,U.isCoprime_num_den,?_⟩,hX,hY⟩
  apply (Int.cast_inj (α:=ℚ)).mp
  push_cast
  rw [hX,hY]
  linear_combination (b:ℚ)^2*gap


theorem make_hit (nx : x≠0) (nn : D≠0) (nt : 3*x^3+2*s*D^2≠0) :
    ∃ A d b X Y R : ℤ, Hit s x D A d b X Y R := by
  let a := (D:ℚ)/x
  let A := a.num
  let d := (a.den:ℤ)
  have nd : 0<d := by unfold d; exact_mod_cast a.den_pos
  have ad : IsCoprime A d := a.isCoprime_num_den
  have ratio : d*D=A*x := by
    apply (Int.cast_inj (α:=ℚ)).mp
    push_cast
    unfold A d
    rw [←Rat.mul_den_eq_num]
    unfold a
    have h : (x:ℚ)≠0 := by exact_mod_cast nx
    push_cast
    field_simp
  have na : A≠0 := by
    intro e
    exact mul_ne_zero nd.ne' nn (by rw [ratio,e,zero_mul])
  have np : 3*d^2*x≠0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ nd.ne')) nx
  have nL : 3*d^2*x+2*(s*A^2)≠0 := by
    intro e
    exact mul_ne_zero (pow_ne_zero 2 nd.ne') nt (by
      linear_combination x^2*e+2*s*(d*D+A*x)*ratio)
  obtain ⟨U,W,nu,gap,line⟩ := conic (3*d^2*x) (s*A^2) A
    (by exact_mod_cast np) (by exact_mod_cast na) (by exact_mod_cast nL)
  obtain ⟨b,X,Y,seed,hX,hY⟩ := clear_conic na nd ad nu gap
  have e : b*d^3*D+(2*X+Y)*d^2*x+s*X*A^2=0 := by
    apply (Int.cast_inj (α:=ℚ)).mp
    push_cast
    rw [hX,hY]
    have hr : (d:ℚ)*D=A*x := by exact_mod_cast ratio
    linear_combination (b:ℚ)*line/3+(b:ℚ)*d^2*hr
  have dv : d^2∣s*X := by
    apply (show IsCoprime (d^2) (A^2) from ad.symm.pow).dvd_of_dvd_mul_right
    exact ⟨-b*d*D-(2*X+Y)*x,by linear_combination e⟩
  obtain ⟨R,hR⟩ := dv
  refine ⟨A,d,b,X,Y,R,seed,ratio,hR,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 nd.ne')
  linear_combination e-A^2*hR

#print axioms make_hit
end ThreeCubesResearch.GUFlex
