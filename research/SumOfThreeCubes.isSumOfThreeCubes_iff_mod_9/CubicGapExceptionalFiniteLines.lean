import CubicGapExceptionalParametrization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Quantitative avoidance of a finite list of projective lines on a smooth
binary conic, using a single finite affine point. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalFiniteLines
open CubicGapExceptionalParametrization Polynomial
variable {K : Type*} [Field K]

def row (A B D x y a b c : K) : K[X] :=
  C (a*x+b*y+c)*(C A+C (2*B)*X+C D*X^2)-
  C 2*(C (A*x+B*y)+C (B*x+D*y)*X)*(C a+C b*X)

theorem row_degree (A B D x y a b c : K) : (row A B D x y a b c).natDegree≤2 := by
  unfold row; compute_degree

theorem row_value (A B D C₀ x y a b c t : K) :
    let Z := project A B D C₀ ![x,y,1] ![1,t,0]
    (row A B D x y a b c).eval t=a*Z 0+b*Z 1+c*Z 2 := by
  dsimp only; simp [row,project,conic,bil]; ring

/-- On a smooth conic a nonempty projective line never contains the
parametrization. Characteristic two is excluded. -/
theorem row_nonzero {A B D x y a b c : K} (det : A*D-B^2≠0)
    (hn : A*x^2+2*B*x*y+D*y^2≠0) (two : (2:K)≠0)
    (non : a≠0 ∨ b≠0 ∨ c≠0) : row A B D x y a b c≠0 := by
  let u := A*x+B*y
  let v := B*x+D*y
  let w := a*x+b*y+c
  let C₀ := A*x^2+2*B*x*y+D*y^2
  let F := row A B D x y a b c
  have coeff : F=Polynomial.C (w*A-2*u*a)+Polynomial.C (2*w*B-2*(u*b+v*a))*X+
        Polynomial.C (w*D-2*v*b)*X^2 := by
    dsimp [F,row,w,u,v]; simp [map_sub,map_mul,map_add,map_ofNat]; ring
  intro hz
  change F=0 at hz
  have all := hz.symm.trans coeff
  have eq (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) all
  have z₀ := eq 0
  have z₁ := eq 1
  have z₂ := eq 2
  simp only [coeff_zero,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at z₀ z₁ z₂
  norm_num at z₀ z₁ z₂
  have vanished (j l : K) :
      w*(A*j^2+2*B*j*l+D*l^2)-2*(u*j+v*l)*(a*j+b*l)=0 := by
    linear_combination -(j^2)*z₀-(j*l)*z₁-(l^2)*z₂
  have tau : A*v^2+2*B*v*(-u)+D*(-u)^2=(A*D-B^2)*C₀ := by
    dsimp [u,v,C₀]; ring
  have wz : w=0 := by
    have e := vanished v (-u)
    rw [tau,show u*v+v*(-u)=0 by ring,mul_zero,zero_mul,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero det hn)
  have wpg : u≠0 ∨ v≠0 := by
    by_contra! h
    apply hn
    calc _ = u*x+v*y := by dsimp [u,v]; ring
         _ = 0 := by rw [h.1,h.2]; ring
  have each (j l : K) : (u*j+v*l)*(a*j+b*l)=0 := by
    have e := vanished j l
    rw [wz,zero_mul,zero_sub,neg_eq_zero] at e
    exact (mul_eq_zero.mp (show (2:K)*((u*j+v*l)*(a*j+b*l))=0 by linear_combination e)).resolve_left two
  have e₀ := each 1 0
  have e₁ := each 0 1
  have e₂ := each 1 1
  simp only [mul_zero,zero_add,add_zero,mul_one] at e₀ e₁ e₂
  have zero : a=0 ∧ b=0 := by
    rcases wpg with h|h
    · have az := (mul_eq_zero.mp e₀).resolve_left h
      refine ⟨az,?_⟩
      by_cases vb : v=0
      · simpa [az,vb,h] using e₂
      · exact (mul_eq_zero.mp e₁).resolve_left vb
    · have bz := (mul_eq_zero.mp e₁).resolve_left h
      refine ⟨?_,bz⟩
      by_cases ua : u=0
      · simpa [bz,ua,h] using e₂
      · exact (mul_eq_zero.mp e₀).resolve_left ua
  rcases non with bad|bad|bad
  · exact bad zero.1
  · exact bad zero.2
  · exact bad (by simpa [w,zero.1,zero.2] using wz)

/-- Every field element is a possible slope. Up to two parameters are lost
per forbidden line, including the line at infinity. -/
theorem avoid {ι : Type*} [Fintype ι] [Fintype K]
    (a b c : ι→K) (non : ∀ i, a i≠0 ∨ b i≠0 ∨ c i≠0)
    (big : 2*(Fintype.card ι+1)<Fintype.card K)
    {A B D C₀ x y : K} (det : A*D-B^2≠0) (cn : C₀≠0) (two : (2:K)≠0)
    (hp : A*x^2+2*B*x*y+D*y^2=C₀) :
    ∃ Z : Fin 3→K, conic A B D C₀ Z=0 ∧ Z 2≠0 ∧ ∀ i, a i*Z 0+b i*Z 1+c i*Z 2≠0 := by
  classical
  have hn := hp.trans_ne cn
  let L i := row A B D x y (a i) (b i) (c i)
  let infinity := row A B D x y 0 0 1
  let T := infinity*∏ i, L i
  have nz : T≠0 := mul_ne_zero (row_nonzero det hn two (Or.inr (Or.inr one_ne_zero)))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => row_nonzero det hn two (non i)))
  have degree : T.natDegree≤2*(Fintype.card ι+1) := by
    apply (natDegree_mul_le ..).trans
    have sumle : (∑ i, (L i).natDegree) ≤ ∑ _ : ι, 2 :=
      Finset.sum_le_sum fun i _ => row_degree ..
    have ss := (natDegree_prod_le Finset.univ L).trans sumle
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ss
    have rr := row_degree A B D x y 0 0 1
    dsimp only [infinity]; omega
  have exists_good : ∃ t : K, T.eval t≠0 := by
    by_contra! bad
    exact nz (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id bad (degree.trans_lt big))
  obtain ⟨t,ht⟩ := exists_good
  let Z := project A B D C₀ ![x,y,1] ![1,t,0]
  have pt : conic A B D C₀ ![x,y,1]=0 := by simp [conic,hp]
  have hz := (mul_ne_zero_iff.mp (show infinity.eval t*(∏ i, (L i).eval t)≠0 by
    simpa only [T,eval_mul,eval_prod] using ht))
  have rows (i) := (Finset.prod_ne_zero_iff.mp hz.2) i (Finset.mem_univ i)
  refine ⟨Z,project_mem pt _,?_,?_⟩
  · simpa only [infinity,row_value (C₀:=C₀),zero_mul,one_mul,zero_add] using hz.1
  · intro i; simpa only [L,row_value (C₀:=C₀)] using rows i

#print axioms row_nonzero
#print axioms avoid
end ThreeCubesResearch.CubicGapExceptionalFiniteLines
