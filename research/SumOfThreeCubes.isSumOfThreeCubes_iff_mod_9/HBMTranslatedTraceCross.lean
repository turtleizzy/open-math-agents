import HBMTranslatedLatticeBox
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.RingTheory.Trace.Basic

/-! The primitive normalized cross-product identity behind HBM 2004
(4.12), from the two field-product lies-in-the-plane conditions. -/
namespace ThreeCubesResearch.HBMTranslatedTraceCross
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox
open scoped Matrix

theorem content_smul (n : ℤ) (r : Vec) : content (n • r)=n.natAbs*content r := by
  simp only [content,Pi.smul_apply,zsmul_eq_mul,Int.natAbs_mul,Nat.gcd_mul_left,Int.cast_id]

theorem primitive_normal (r x y : Vec) (primitive : content r=1)
    (ox : r ⬝ᵥ x=0) (oy : r ⬝ᵥ y=0) :
    ∃ k : ℤ,x ⨯₃ y=k • r ∧ k.natAbs=content (x ⨯₃ y) := by
  obtain ⟨b,bez⟩ := bezout r primitive
  have dot : r ⬝ᵥ b=1 := by rw [dotProduct_comm];exact bez
  have cr : r ⨯₃ (x ⨯₃ y)=0 := by
    rw [cross_cross_eq_smul_sub_smul',oy,dotProduct_comm x r,ox];simp
  let k := b ⬝ᵥ (x ⨯₃ y)
  have e := cross_cross_eq_smul_sub_smul' b r (x ⨯₃ y)
  rw [cr,map_zero,dot,one_smul,eq_comm,sub_eq_zero] at e
  refine ⟨k,e.symm,?_⟩
  rw [e.symm,content_smul,primitive,mul_one]

variable {K : Type*} [Field K] [Algebra ℚ K]

def fieldVector (v : Fin 3→K) (a : Vec) := ∑ i,(a i:ℚ) • v i

theorem annihilator (ℓ : K→ₗ[ℚ]ℚ) (v : Fin 3→K) (a b : Vec) (β : K)
    (coordinates : ∀ i,(b i:ℚ)=ℓ (v i*β)) (plane : ℓ (fieldVector v a*β)=0) :
    a ⬝ᵥ b=0 := by
  have identity : ((a ⬝ᵥ b:ℤ):ℚ)=ℓ (fieldVector v a*β) := by
    dsimp only [dotProduct,fieldVector]
    rw [sum_mul,map_sum,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul,coordinates,smul_mul_assoc,map_smul];rfl
  exact_mod_cast identity.trans plane

theorem field_normal (ℓ : K→ₗ[ℚ]ℚ) (v : Fin 3→K) (a x y : Vec) (β₁ β₂ : K)
    (primitive : content a=1)
    (bx : ∀ i,(x i:ℚ)=ℓ (v i*β₁)) (by' : ∀ i,(y i:ℚ)=ℓ (v i*β₂))
    (px : ℓ (fieldVector v a*β₁)=0) (py : ℓ (fieldVector v a*β₂)=0) :
    x ⨯₃ y=(content (x ⨯₃ y):ℤ) • a ∨ x ⨯₃ y=(-(content (x ⨯₃ y):ℤ)) • a := by
  obtain ⟨k,eq,magnitude⟩ := primitive_normal a x y primitive (annihilator ℓ v a x _ bx px) (annihilator ℓ v a y _ by' py)
  obtain pos|neg := Int.natAbs_eq k
  · exact Or.inl (eq.trans (congrArg (fun n : ℤ => n • a) (pos.trans (congrArg Nat.cast magnitude))))
  · exact Or.inr (eq.trans (congrArg (fun n : ℤ => n • a) (neg.trans (congrArg (fun n : ℕ => -(n:ℤ)) magnitude))))

#print axioms field_normal
end ThreeCubesResearch.HBMTranslatedTraceCross
