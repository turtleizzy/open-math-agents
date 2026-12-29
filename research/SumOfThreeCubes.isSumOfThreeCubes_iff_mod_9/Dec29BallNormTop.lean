import Dec29BallNormCubic

/-! Degree of the norm on a cubic pencil. -/
namespace ThreeCubesResearch.BallNorm

open Polynomial MapThree
variable {K : Type*} [Field K] {p q : K[X]} {d n : ℕ} {a b : K}

private theorem plus (h : Top p n a) (k : Top q n b) : Top (p+q) n (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 k.1),by rw [coeff_add,h.2,k.2]⟩

private theorem cube (h : Top p n a) : Top (p^3) (3*n) (a^3) := by
  rw [pow_succ p 2,show 3*n=2*n+n by omega,pow_succ a 2]
  exact h.sq.mul h

theorem top_cubic {P Q R H : K[X]} {A B C L : K}
    (hp : Top P (d+2) A) (hq : Top Q (d+1) B) (hr : Top R d C) (hf : Top H 3 L)
    (hw : A^3+L*B^3+L^2*C^3-3*L*A*B*C≠0) :
    (P^3+H*Q^3+H^2*R^3-3*H*P*Q*R).natDegree=3*(d+2) := by
  have e1 := hf.mul (cube hq)
  have e2 := hf.sq.mul (cube hr)
  have k : Top (3:K[X]) 0 3 := by
    rw [← show Polynomial.C (3:K) = (3:K[X]) from map_ofNat _ 3]
    exact ⟨le_of_eq (natDegree_C _),by simp⟩
  have e3 := (((k.mul hf).mul hp).mul hq).mul hr
  rw [show 3+3*(d+1)=3*(d+2) by omega] at e1
  rw [show 2*3+3*d=3*(d+2) by omega] at e2
  rw [show 0+3+(d+2)+(d+1)+d=3*(d+2) by omega] at e3
  have h := plus (plus (cube hp) e1) e2
  apply natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_sub_le _ _).trans (max_le h.1 e3.1))
  rw [coeff_sub,h.2,e3.2]
  exact hw

#print axioms top_cubic

end ThreeCubesResearch.BallNorm
