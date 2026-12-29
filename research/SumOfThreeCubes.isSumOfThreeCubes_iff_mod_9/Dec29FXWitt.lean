import Dec29FXGauss

/-!
The determinant transform after imposing the three linear tests from
Dec26GCMatrix. The additional three frequency parameters h are unrestricted.
-/

namespace ThreeCubesResearch.FX.Witt

open Matrix Finset ThreeCubesResearch.FX.Gauss

abbrev Tri (R : Type*) := R × R × R

variable {R : Type*} [CommRing R]

def dot (a b : Tri R) : R := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def A (x u h : Tri R) : Mat R :=
  !![u.1, x.2.1, x.1-x.2.1+x.2.2+u.2.2-u.2.1-h.2.2;
    -x.1-x.2.1+x.2.2+u.2.2-u.2.1+h.2.1, -x.2.1+x.2.2+u.2.2, -x.2.1-x.2.2-h.1;
    -x.2.2, -x.1, x.2.1-x.2.2+u.2.1]

def matrix (R : Type*) [CommRing R] : (Tri R × Tri R × Tri R) ≃ Mat R where
  toFun := fun (h,u,x) => A x u h
  invFun X :=
    ((-X 0 1-X 1 2+X 2 0,-X 0 1+X 1 0-X 1 1-X 2 0-X 2 1+X 2 2,
      X 0 1-X 0 2+X 1 1+X 2 0-X 2 1-X 2 2),
     (X 0 0,X 2 2-X 0 1-X 2 0,X 0 1+X 1 1+X 2 0),
     (-X 2 1,X 0 1,-X 2 0))
  left_inv := by
    rintro ⟨⟨h,k,l⟩,⟨u,v,w⟩,x,y,z⟩
    simp [A]
    all_goals repeat' first | constructor | ring
  right_inv := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring

theorem pairing (a v h x u b : Tri R) :
    (A a v h * A x u b).trace=(dot u v+dot x h)+dot a b := by
  simp [A,dot,trace_fin_three]
  ring

theorem level (x : Tri R) : (A x 0 0).det=x.1^3+x.2.1^3+x.2.2^3 := by
  simp [A,det_fin_three]
  ring

variable [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ}

private theorem orthogonality (hψ : ψ.IsPrimitive) (b : Tri R) :
    (∑ a : Tri R, ψ (dot a b)) = if b=0 then (Fintype.card R:ℂ)^3 else 0 := by
  obtain ⟨x,y,z⟩ := b
  simp only [dot,Fintype.sum_prod_type,AddChar.map_add_eq_mul]
  have he :
      (∑ a : R, ∑ b : R, ∑ c : R, ψ (a*x)*ψ (b*y)*ψ (c*z)) =
      (∑ a : R, ψ (a*x))*(∑ b : R, ψ (b*y))*(∑ c : R, ψ (c*z)) := by
    simp_rw [← mul_sum,← sum_mul,← mul_sum,← sum_mul]
  rw [he]
  simp_rw [AddChar.sum_mulShift _ hψ]
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> by_cases hz : z=0 <;>
    simp [Prod.mk_eq_zero,hx,hy,hz,pow_succ,mul_assoc]

omit [DecidableEq R] in
private theorem swap (f : Mat R → ℂ) :
    (∑ X : Mat R, f X) = ∑ X : (Tri R × Tri R × Tri R), f (A X.2.2 X.2.1 X.1) := by
  symm
  exact Fintype.sum_equiv (matrix R) _ _ fun _ => rfl

theorem slice (hψ : ψ.IsPrimitive) (f : Mat R → ℂ) (v h : Tri R) :
    (∑ a : Tri R, ∑ X : Mat R, f X * ψ (A a v h * X).trace) =
    (Fintype.card R:ℂ)^3 * ∑ u : Tri R, ∑ x : Tri R,
      f (A x u 0) * ψ (dot u v+dot x h) := by
  rw [sum_comm,swap]
  have he (X : Tri R × Tri R × Tri R) :
      (∑ a : Tri R, f (A X.2.2 X.2.1 X.1) * ψ (A a v h * A X.2.2 X.2.1 X.1).trace) =
      if X.1=0 then (Fintype.card R:ℂ)^3 *
        (f (A X.2.2 X.2.1 0) * ψ (dot X.2.1 v+dot X.2.2 h)) else 0 := by
    obtain ⟨b,u,x⟩ := X
    simp only [pairing, AddChar.map_add_eq_mul _ (_+_) (dot _ _),← mul_sum,
      orthogonality hψ]
    by_cases hb : b=0 <;> simp [hb]
    ring
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_ite_irrel]
  simp only [Fintype.sum_ite_eq',sum_const_zero,mul_sum]
  rw [Fintype.sum_prod_type]

end ThreeCubesResearch.FX.Witt

#print axioms ThreeCubesResearch.FX.Witt.matrix
#print axioms ThreeCubesResearch.FX.Witt.pairing
#print axioms ThreeCubesResearch.FX.Witt.level
#print axioms ThreeCubesResearch.FX.Witt.slice

namespace ThreeCubesResearch.FX.Witt

open Matrix Finset ThreeCubesResearch.FX.Gauss

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ} {χ : MulChar F ℂ}

theorem reciprocity (hψ : ψ.IsPrimitive) (hχ : ∃ t : F, t ≠ 0 ∧ χ t ≠ 1) (v h : Tri F) :
    (∑ u : Tri F, ∑ x : Tri F, χ (A x u 0).det * ψ (dot u v+dot x h)) =
      G ψ χ ^ 3 * ∑ a : Tri F, χ⁻¹ (A a v h).det := by
  apply mul_left_cancel₀ (show (Fintype.card F:ℂ)^3 ≠ 0 from
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [← slice hψ (fun X => χ X.det) v h, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  exact gauss_matrix hψ hχ (A a v h)

#print axioms reciprocity

end ThreeCubesResearch.FX.Witt
