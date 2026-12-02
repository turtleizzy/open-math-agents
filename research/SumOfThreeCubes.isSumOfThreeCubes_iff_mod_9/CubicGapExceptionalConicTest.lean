import CubicGapExceptionalParametrization
import Mathlib

/-! A rational affine conic point avoiding a further cubic, using one
nonvanishing test at a point at infinity over an extension. -/
namespace ThreeCubesResearch.CubicGapExceptionalConicTest
open CubicGapExceptionalContraction Polynomial
noncomputable section
variable {K : Type*} [Field K]

def Q (A B D x y : K) := A*x^2+2*B*x*y+D*y^2
def Bform (A B D x y u v : K) := A*x*u+B*(x*v+y*u)+D*y*v
def test {R : Type*} [CommRing R] (a b c d l m x y r : R) := cubic a b c d x y+(l*x+m*y)*r^2

theorem nonorthogonal (A B D x y z : K) (det : A*D-B^2≠0) (n : Q A B D x y≠0)
    (root : Q A B D 1 z=0) : Bform A B D x y 1 z≠0 := by
  intro bad
  have hh : (A*D-B^2)*(x*z-y)^2=0 := by
    have id : Q A B D x y*Q A B D 1 z-Bform A B D x y 1 z^2=(A*D-B^2)*(x*z-y)^2 := by
      dsimp [Q,Bform]; ring
    rw [←id,root,bad]; ring
  have yz : y=x*z := (sub_eq_zero.mp ((sq_eq_zero_iff).mp ((mul_eq_zero.mp hh).resolve_left det))).symm
  apply n
  rw [yz]; dsimp [Q] at root ⊢; linear_combination x^2*root

theorem avoid [Fintype K] {L : Type*} [Field L] (f : K→+*L) (A B D C₀ x y a b c d l m : K)
    (det : A*D-B^2≠0) (cn : C₀≠0) (two : (2:K)≠0) (point : Q A B D x y=C₀)
    (z : L) (root : Q (f A) (f B) (f D) 1 z=0)
    (non : cubic (f a) (f b) (f c) (f d) 1 z≠0) (degree : 8<Fintype.card K) :
    ∃ u v : K, Q A B D u v=C₀ ∧ test a b c d l m u v 1≠0 := by
  let W : K[X] := C A+C (2*B)*X+C D*X^2
  let H : K[X] := C (A*x+B*y)+C (B*x+D*y)*X
  let U : K[X] := C x*W-2*H
  let V : K[X] := C y*W-2*H*X
  let T := test (C a) (C b) (C c) (C d) (C l) (C m) U V W
  let e := eval₂RingHom f z
  have ew : e W=0 := by simpa [e,W,Q,map_ofNat] using root
  have eh : e H≠0 := by
    have d' : (f A)*(f D)-(f B)^2≠0 := by simpa using f.injective.ne det
    have n' : Q (f A) (f B) (f D) (f x) (f y)≠0 := by
      have g := f.injective.ne (point.trans_ne cn)
      simpa [Q,map_ofNat] using g
    have ne := nonorthogonal (f A) (f B) (f D) (f x) (f y) z d' n' root
    have eqn : e H=Bform (f A) (f B) (f D) (f x) (f y) 1 z := by simp [e,H,Bform]; ring
    rwa [eqn]
  have ez : e U= -(2*e H) := by simp [U,ew,map_ofNat]
  have ev : e V= -(2*e H)*z := by
    have ex : e X=z := by simp [e]
    simp [V,ew,map_ofNat,ex]
  have tN : T≠0 := by
    intro tt
    have val : e T=0 := by rw [tt,map_zero]
    have push : e T=(-(2*e H))^3*cubic (f a) (f b) (f c) (f d) 1 z := by
      dsimp only [T,test,cubic]
      simp only [map_add,map_mul,map_pow,ez,ev,ew,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero]
      simp [e]; ring
    rw [push] at val
    have nn : (2:L)≠0 := by simpa only [map_ofNat,map_zero] using f.injective.ne two
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero nn eh))) non) val
  have wN : W≠0 := by
    intro h
    have e0 := congrArg (fun p : K[X] => p.coeff 0) h
    have e1 := congrArg (fun p : K[X] => p.coeff 1) h
    have e2 := congrArg (fun p : K[X] => p.coeff 2) h
    simp only [W,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_zero] at e0 e1 e2
    norm_num at e0 e1 e2
    apply det; simp_all
  have wd : W.natDegree≤2 := by dsimp [W]; compute_degree
  have ud : U.natDegree≤2 := by dsimp [U,H,W]; compute_degree
  have vd : V.natDegree≤2 := by dsimp [V,H,W]; compute_degree
  have td : T.natDegree≤6 := by dsimp [T,test,cubic]; compute_degree <;> omega
  have dd : (W*T).natDegree≤8 := (natDegree_mul_le ..).trans (Nat.add_le_add wd td)
  obtain ⟨t,ht⟩ : ∃ t : K, (W*T).eval t≠0 := by
    by_contra! never
    exact (mul_ne_zero wN tN) (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id never (dd.trans_lt degree))
  rw [eval_mul] at ht
  obtain ⟨wn,tn⟩ := mul_ne_zero_iff.mp ht
  let u := U.eval t/W.eval t
  let v := V.eval t/W.eval t
  refine ⟨u,v,?_,?_⟩
  · have bal : Q A B D (U.eval t) (V.eval t) = C₀*(W.eval t)^2 := by
      simp [Q,U,V,W,H]; dsimp [Q] at point; linear_combination (A+2*B*t+D*t^2)^2*point
    dsimp [u,v,Q] at bal ⊢; field_simp; linear_combination bal
  · intro zero
    apply tn
    have eqn : test a b c d l m u v 1*(W.eval t)^3=T.eval t := by
      simp [T,test,cubic,u,v]; field_simp
    rw [zero,zero_mul] at eqn; exact eqn.symm

#print axioms avoid
end
end ThreeCubesResearch.CubicGapExceptionalConicTest
