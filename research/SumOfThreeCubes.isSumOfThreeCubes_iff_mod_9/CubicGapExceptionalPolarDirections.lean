import CubicGapExceptionalNullEliminant

/-! Generic polar-null shifts in the actual tangent chart, whose third
coefficient vanishes. The midpoint and shift can both avoid any prescribed
finite set of exceptional slopes. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalPolarDirections
open CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry
open CubicGapExceptionalNullEliminant Polynomial
variable {K : Type*} [Field K] [CharZero K]

theorem generic (a b d k : K) (an : a≠0) (dn : d≠0) (kn : k≠0)
    (P Q : K[X]) (pn : P≠0) (qn : Q≠0) :
    ∃ z : K, let t := dx a b 0 1 z; let s := -dy b 0 d 1 z
             t≠0 ∧ P.eval (s/t)≠0 ∧ Q.eval z≠0 ∧
             hessian a b 0 d 1 z≠0 ∧ aux a b 0 d k 1 z≠0 := by
  classical
  let T : K[X] := C (3*a)+C (2*b)*X
  let Z : K[X] := C b+C (3*d)*X^2
  let H : K[X] := C (b^2)+C (-9*a*d)*X+C (-3*b*d)*X^2
  let L : K[X] := C b+C (3*a*k)*X+C (2*b*k+3*d)*X^2
  let Zeros := P.roots.toFinset
  have tn : T≠0 := by
    intro bad
    have zero := congrArg (eval (0:K)) bad
    simp [T,an] at zero
  have hn : H≠0 := by
    intro bad
    have zero := congrArg (fun f : K[X] => f.coeff 1) bad
    simp only [H,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at zero
    norm_num [an,dn,kn] at zero
  have ln : L≠0 := by
    intro bad
    have zero := congrArg (fun f : K[X] => f.coeff 1) bad
    simp only [L,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at zero
    norm_num [an,dn,kn] at zero
  have sep (v : K) : Z+C v*T≠0 := by
    intro bad
    have zero := congrArg (fun f : K[X] => f.coeff 2) bad
    simp only [Z,T,mul_add,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at zero
    norm_num [an,dn,kn] at zero
  let R := (T*H*L*Q)*(∏ v∈Zeros, (Z+C v*T))
  have rn : R≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero tn hn) ln) qn)
    (Finset.prod_ne_zero_iff.mpr fun v _ => sep v)
  obtain ⟨z,zout⟩ := R.roots.toFinset.finite_toSet.exists_notMem
  have good : R.eval z≠0 := fun bad => zout (Multiset.mem_toFinset.mpr ((mem_roots rn).mpr bad))
  simp only [R,Polynomial.eval_mul,Polynomial.eval_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at good
  have ht : T.eval z=dx a b 0 1 z := by simp [T,dx] <;> ring
  have hz : Z.eval z=dy b 0 d 1 z := by simp [Z,dy]
  have hh : H.eval z=hessian a b 0 d 1 z := by simp [H,hessian] <;> ring
  have hl : L.eval z=aux a b 0 d k 1 z := by simp [L,aux,polar] <;> ring
  obtain ⟨⟨⟨⟨tOK,hOK⟩,lOK⟩,qOK⟩,all⟩ := good
  refine ⟨z,ht ▸ tOK,?_,qOK,hh ▸ hOK,hl ▸ lOK⟩
  intro bad
  let v := -(dy b 0 d 1 z)/dx a b 0 1 z
  have atRoot : v∈Zeros := Multiset.mem_toFinset.mpr ((mem_roots pn).mpr bad)
  apply all v atRoot
  rw [eval_add,eval_mul,eval_C,hz,ht]
  dsimp [v]
  field_simp [ht ▸ tOK] <;> ring

theorem rotated {R : Type*} [Field R] (a b c d x y : R) :
    polar a b c d (-dy b c d x y) (dx a b c x y) x y=0 ∧
    hessian a b c d (-dy b c d x y) (dx a b c x y)=hessian a b c d x y^2 := by
  constructor <;> dsimp [polar,hessian,dx,dy] <;> ring

#print axioms generic
#print axioms rotated
end ThreeCubesResearch.CubicGapExceptionalPolarDirections
