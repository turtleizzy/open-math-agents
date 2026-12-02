import CubicGapExceptionalSplitAuxiliary

/-! A split nondegenerate binary quadratic assumes a nonsquare value
outside any list of forbidden projective directions over a large finite field. -/
namespace ThreeCubesResearch.CubicGapExceptionalNonsquareDirection
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def row (a b c d θ h j : K) : K[X] :=
  C (j*a-h*b)+C ((h*d-j*c)*θ)*X^2

theorem row_nonzero (a b c d θ h j : K) (det : a*d-b*c≠0) (th : θ≠0) (non : h≠0 ∨ j≠0) :
    row a b c d θ h j≠0 := by
  intro zero
  have e₀ := congrArg (fun p : K[X] => p.coeff 0) zero
  have e₂ := congrArg (fun p : K[X] => p.coeff 2) zero
  simp only [row,coeff_add,coeff_zero,coeff_C_mul,coeff_C,coeff_X_pow] at e₀ e₂
  norm_num at e₀ e₂
  have q : h*d-j*c=0 := e₂.resolve_right th
  rcases non with hn|jn
  · apply (mul_ne_zero hn det)
    linear_combination a*q+c*e₀
  · apply (mul_ne_zero jn det)
    linear_combination b*q+d*e₀

theorem avoid {ι : Type*} [Fintype ι] [Fintype K] (a b c d μ : K)
    (det : a*d-b*c≠0) (mu : μ≠0) (odd : ringChar K≠2) (h j : ι→K)
    (non : ∀ i, h i≠0 ∨ j i≠0) (big : 1+2*Fintype.card ι<Fintype.card K) :
    ∃ s t : K, ¬IsSquare (μ*(a*s+b*t)*(c*s+d*t)) ∧ ∀ i, h i*s+j i*t≠0 := by
  classical
  obtain ⟨η,nonsquare⟩ := FiniteField.exists_nonsquare odd
  have en : η≠0 := by rintro rfl; exact nonsquare IsSquare.zero
  let θ := η/μ
  have th : θ≠0 := div_ne_zero en mu
  let L i := row a b c d θ (h i) (j i)
  let T : K[X] := X*∏ i, L i
  have nz : T≠0 := mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => row_nonzero _ _ _ _ _ _ _ det th (non i)))
  have dd (i : ι) : (L i).natDegree≤2 := by dsimp [L,row]; compute_degree
  have degree : T.natDegree≤1+2*Fintype.card ι := by
    apply (natDegree_mul_le ..).trans
    have sumle : (∑ i, (L i).natDegree)≤∑ _ : ι, 2 := Finset.sum_le_sum (fun i _ => dd i)
    simpa [Nat.mul_comm] using add_le_add (le_of_eq (natDegree_X (R:=K))) ((natDegree_prod_le ..).trans sumle)
  have ex : ∃ x : K, T.eval x≠0 := by
    by_contra! bad
    exact nz (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id bad (degree.trans_lt big))
  obtain ⟨x,past⟩ := ex
  have hx := mul_ne_zero_iff.mp (show x*∏ i, (L i).eval x≠0 by simpa only [T,eval_mul,eval_X,eval_prod] using past)
  let z := θ*x^2
  let s := d*z-b
  let t := a-c*z
  refine ⟨s,t,?_,?_⟩
  · intro sq
    obtain ⟨w,ew⟩ := sq
    have eqn : μ*(a*s+b*t)*(c*s+d*t)=η*(x*(a*d-b*c))^2 := by
      dsimp [s,t,z,θ]; field_simp; ring
    apply nonsquare
    refine ⟨w/(x*(a*d-b*c)),?_⟩; field_simp [hx.1,det]
    linear_combination -eqn+ew
  · intro i
    have n := Finset.prod_ne_zero_iff.mp hx.2 i (Finset.mem_univ i)
    have e : (L i).eval x=h i*s+j i*t := by dsimp [L,row,s,t,z]; simp; ring
    rwa [←e]

#print axioms avoid
end
end ThreeCubesResearch.CubicGapExceptionalNonsquareDirection
