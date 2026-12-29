import Dec29FXDetFourier
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.MulChar.Basic

/-!
Matrix Gauss sums on the full 3-by-3 matrix space over a finite field.
We use the pairing tr(AX) with the positive additive character.
-/

namespace ThreeCubesResearch.FX.Gauss

open Finset Matrix ThreeCubesResearch.FX.DetFourier

abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R
abbrev Nine (R : Type*) := R × R × R × R × R × R × R × R × R

def matrixEquiv (R : Type*) : Nine R ≃ Mat R where
  toFun := fun (x,a,c,y,b,d,e,f,z) => !![x,a,b; c,y,d; e,f,z]
  invFun X := (X 0 0,X 0 1,X 1 0,X 1 1,X 0 2,X 1 2,X 2 0,X 2 1,X 2 2)
  left_inv := by rintro ⟨x,a,c,y,b,d,e,f,z⟩; rfl
  right_inv := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
variable {ψ : AddChar R ℂ}

theorem identity_transform (hψ : ψ.IsPrimitive) (n : R) :
    (∑ X : Mat R, if X.det=n then ψ X.trace else 0) =
      (Fintype.card R:ℂ)^3 * K3 ψ n := by
  rw [← det3 hψ]
  let diagTerms : Nine R → ℂ := fun (x,a,c,y,b,d,e,f,z) =>
    if DetFourier.det x a c y b d e f z=n then ψ (x+y+z) else 0
  have h : ∑ X : Mat R, (if X.det=n then ψ X.trace else 0) = ∑ m, diagTerms m := by
    symm
    apply Fintype.sum_equiv (matrixEquiv R)
    rintro ⟨x,a,c,y,b,d,e,f,z⟩
    have he : DetFourier.det x a c y b d e f z=
      (!![x,a,b; c,y,d; e,f,z] : Mat R).det := by
        simp [det_fin_three,DetFourier.det]
        ring
    simp [diagTerms,matrixEquiv,trace_fin_three,he,show x+y+z=x+(y+z) by ring]
  rw [h]
  simp only [diagTerms,Fintype.sum_prod_type]

end ThreeCubesResearch.FX.Gauss

namespace ThreeCubesResearch.FX.Gauss

open Finset Matrix ThreeCubesResearch.FX.DetFourier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ} {χ : MulChar F ℂ}

noncomputable def G (ψ : AddChar F ℂ) (χ : MulChar F ℂ) : ℂ :=
  ∑ t : F, χ t * ψ t

private theorem average (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (x : F) :
    (∑ m : F, χ m * ∑ t : F, if t*x=1 then ψ (t*m) else 0) =
      χ x * G ψ χ := by
  by_cases hx : x=0
  · simp [hx,MulChar.map_zero]
  have he (t : F) : t*x=1 ↔ t=x⁻¹ := by
    rw [← one_div,eq_div_iff hx]
  simp_rw [he]
  simp only [Fintype.sum_ite_eq']
  unfold G
  rw [mul_sum]
  symm
  apply Fintype.sum_bijective _ (mulLeft_bijective₀ x hx)
  intro t
  rw [map_mul,inv_mul_cancel_left₀ hx,mul_assoc]

private theorem convolution (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (w : F → ℂ) :
    (∑ m : F, χ m * ∑ x : F, w x * ∑ t : F, if t*x=1 then ψ (t*m) else 0) =
      (∑ x : F, χ x*w x) * G ψ χ := by
  simp_rw [mul_sum]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have he (m t : F) :
      χ m * (w x * (if t*x=1 then ψ (t*m) else 0)) =
      w x * (χ m * (if t*x=1 then ψ (t*m) else 0)) := by ring
  simp_rw [he,← mul_sum,average]
  ring

theorem mellin (ψ : AddChar F ℂ) (χ : MulChar F ℂ) :
    ∑ m : F, χ m * K3 ψ m = G ψ χ ^ 3 := by
  have h2 (m : F) : K2 ψ m =
      ∑ x : F, ψ x * ∑ t : F, if t*x=1 then ψ (t*m) else 0 := by
    unfold K2
    simp_rw [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
    by_cases h : t*x=1 <;> simp [h,AddChar.map_add_eq_mul]
  unfold K3
  rw [convolution ψ χ (K2 ψ)]
  simp_rw [h2]
  rw [convolution ψ χ ψ]
  unfold G
  ring

noncomputable def sigma (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (A : Mat F) : ℂ :=
  ∑ X : Mat F, χ X.det * ψ (A*X).trace

theorem sigma_one (hψ : ψ.IsPrimitive) (χ : MulChar F ℂ) :
    sigma ψ χ 1 = (Fintype.card F:ℂ)^3 * G ψ χ ^ 3 := by
  rw [← mellin,mul_sum]
  have he (m : F) : (Fintype.card F:ℂ)^3*(χ m*K3 ψ m) =
      χ m*(∑ X : Mat F, if X.det=m then ψ X.trace else 0) := by
    rw [identity_transform hψ]
    ring
  simp_rw [he,mul_sum]
  rw [sum_comm]
  unfold sigma
  refine sum_congr rfl fun X _ => ?_
  simp [mul_ite]

end ThreeCubesResearch.FX.Gauss

#print axioms ThreeCubesResearch.FX.Gauss.identity_transform
#print axioms ThreeCubesResearch.FX.Gauss.mellin
#print axioms ThreeCubesResearch.FX.Gauss.sigma_one

namespace ThreeCubesResearch.FX.Gauss

open Finset Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ} {χ : MulChar F ℂ}

omit [DecidableEq F] in
private theorem change (ψ : AddChar F ℂ) (χ : MulChar F ℂ)
    (A P : Mat F) (hP : IsUnit P) :
    sigma ψ χ A=χ P.det * sigma ψ χ (A*P) := by
  obtain ⟨p,rfl⟩ := hP
  unfold sigma
  rw [mul_sum]
  symm
  apply Fintype.sum_bijective _ (Units.mulLeft_bijective p)
  intro X
  rw [det_mul,map_mul,mul_assoc,mul_assoc]

omit [Fintype F] [DecidableEq F] in
private theorem det_rank_one (a b : Fin 3 → F) :
    (1+vecMulVec a b).det=1+a ⬝ᵥ b := by
  simp [det_fin_three,vecMulVec,dotProduct,Fin.sum_univ_three]
  ring

omit [Fintype F] [DecidableEq F] in
private theorem fixing {A : Mat F} (hA : A.det=0) (r : F) :
    ∃ P : Mat F, P.det=r ∧ A*P=A := by
  obtain ⟨a,ha,ha'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let b : Fin 3 → F := Pi.single i ((r-1)/a i)
  refine ⟨1+vecMulVec a b,?_,?_⟩
  · rw [det_rank_one]
    unfold b
    rw [dotProduct_single,mul_div_cancel₀ _ hi]
    ring
  · rw [mul_add,mul_one,mul_vecMulVec,ha']
    simp

omit [DecidableEq F] in
theorem sigma_singular (ψ : AddChar F ℂ) (hχ : ∃ t : F, t ≠ 0 ∧ χ t ≠ 1)
    {A : Mat F} (hA : A.det=0) : sigma ψ χ A=0 := by
  obtain ⟨r,hr,hr'⟩ := hχ
  obtain ⟨P,hP,hAP⟩ := fixing hA r
  have hu : IsUnit P := by rw [isUnit_iff_isUnit_det,hP]; exact isUnit_iff_ne_zero.mpr hr
  have h := change ψ χ A P hu
  rw [hP,hAP] at h
  have h' : (χ r-1)*sigma ψ χ A=0 := by rw [sub_mul,← h,one_mul,sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hr')

theorem gauss_matrix (hψ : ψ.IsPrimitive) (hχ : ∃ t : F, t ≠ 0 ∧ χ t ≠ 1)
    (A : Mat F) : sigma ψ χ A = (Fintype.card F:ℂ)^3 * G ψ χ ^ 3 * χ⁻¹ A.det := by
  by_cases ha : A.det=0
  · rw [sigma_singular ψ hχ ha,ha,MulChar.map_zero,mul_zero]
  have hu : IsUnit A := by rw [isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr ha
  have h := change ψ χ 1 A hu
  rw [one_mul,sigma_one hψ] at h
  rw [h,MulChar.inv_apply']
  have hc : χ A.det * χ A.det⁻¹=1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  rw [mul_right_comm,hc,one_mul]

#print axioms sigma_singular
#print axioms gauss_matrix

end ThreeCubesResearch.FX.Gauss
