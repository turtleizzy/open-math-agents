import HBMTranslatedPolynomialKernel
import HBMTranslatedTraceCross

/-! Integral polynomial coordinates for the genuine field-linear maps
in HBM 2002 (6.4) and 2004 (5.1). A common positive integer clears every
chosen face on either row simultaneously. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIntegralTrace
open Finset Matrix MvPolynomial HBMTranslatedPrimitiveTriples HBMTranslatedPolynomialKernel
  HBMTranslatedTraceCross HBMTranslatedLatticeChart
open scoped Matrix Classical

theorem common {ι : Type*} [Fintype ι] (f : ι→ℚ) :
    ∃ d : ℕ,0<d ∧ ∃ c : ι→ℤ,∀ i,(c i:ℚ)=d*f i := by
  let d := ∏ i,(f i).den
  have dp : 0<d := prod_pos fun i _ => (f i).den_pos
  have dvd (i) : (f i).den∣d := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  choose k hk using dvd
  refine ⟨d,dp,fun i => (k i:ℤ)*(f i).num,fun i => ?_⟩
  have a : ((f i).den:ℚ)*f i=(f i).num := by
    have dd : ((f i).den:ℚ)≠0 := by exact_mod_cast (f i).den_nz
    exact (mul_comm _ _).trans ((div_eq_iff dd).1 (f i).num_div_den).symm
  rw [hk i];push_cast;rw [←a];ring

def face (A C : Mat) (side : Fin 3→(Fin 3⊕Fin 3)) : Poly :=
  ∑ i,∑ j,MvPolynomial.C (C i j)*MvPolynomial.X (side i)*minorP A (j+1) (j+2)

theorem eval_face (A C : Mat) (x y : Vec) (side : Fin 3→(Fin 3⊕Fin 3)) :
    ev (face A C side) x y=
      ∑ i,∑ j,C i j*Sum.elim x y (side i)*((A *ᵥ x) ⨯₃ (A *ᵥ y)) j := by
  have idx (j : Fin 3) : ev (minorP A (j+1) (j+2)) x y=((A *ᵥ x) ⨯₃ (A *ᵥ y)) j := by
    rw [eval_minor];fin_cases j <;> rfl
  change MvPolynomial.eval (Sum.elim x y) _=_
  unfold ev at idx
  simp only [face,map_sum,map_mul,eval_C,eval_X,idx]

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem expand (ℓ : K→ₗ[ℚ]ℚ) (b v : Fin 3→K) (u z : Vec) :
    ℓ (fieldVector b u*fieldVector v z)=
      ∑ i,∑ j,ℓ (b i*v j)*(u i:ℚ)*(z j:ℚ) := by
  simp only [fieldVector,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring

/-- Includes both of the original hat rows, every trace functional, and
the rational basis factor occurring in the second input coordinate. -/
theorem clear {ι : Type*} [Fintype ι] (ℓ : ι→K→ₗ[ℚ]ℚ)
    (b v : Fin 3→K) (A : Mat) (side : ι→Fin 3→(Fin 3⊕Fin 3)) :
    ∃ d : ℕ,0<d ∧ ∃ P : ι→Poly,∀ t x y,
      (ev (P t) x y:ℚ)=(d:ℚ)*ℓ t (fieldVector b (fun i => Sum.elim x y (side t i))*
      fieldVector v ((A *ᵥ x) ⨯₃ (A *ᵥ y))) := by
  obtain ⟨d,dp,c,hc⟩ := common (fun p : ι×Fin 3×Fin 3 => ℓ p.1 (b p.2.1*v p.2.2))
  let C (t : ι) : Mat := fun i j => c (t,i,j)
  refine ⟨d,dp,fun t => face A (C t) (side t),?_⟩
  intro t x y
  rw [eval_face,expand,mul_sum]
  push_cast
  apply sum_congr rfl;intro i _;rw [mul_sum]
  apply sum_congr rfl;intro j _
  dsimp only [C];rw [hc];ring

#print axioms common
#print axioms eval_face
#print axioms expand
#print axioms clear
end ThreeCubesResearch.HBMTranslatedIntegralTrace
