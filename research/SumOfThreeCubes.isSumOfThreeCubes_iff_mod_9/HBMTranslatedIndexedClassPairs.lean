import HBMTranslatedPolynomialKernel
import HBMTranslatedClassCompletedEnergy

/-! The genuine sum of the absolute values in (4.17), with arbitrary
additional polynomial congruences including the cleared translated trace
conditions, is bounded by the two original complete class energies. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIndexedClassPairs
open Finset Matrix NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedGridParseval HBMTranslatedIndexedEnergy HBMTranslatedPolynomialKernel
  HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox HBMTranslatedLatticeChart HBMTranslatedSmallCRT
  HBMTranslatedFactorPairsEnergy HBMTranslatedIntegerCube HBMTranslatedClassCompletedEnergy
  HBMTranslatedLowClassEnergy HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
open scoped Matrix Classical

theorem spectrum {Q : ℕ} [NeZero Q] {α : Type*} (U : Finset α) (v : α→Vec) (a : α→ℂ) :
    (∑ b∈residues Q,‖∑ s∈U,a s*ip (Q,b) (v s)‖^2)=
     ∑ w : Grid Q 3,‖∑ s∈U,a s*base w (residue Q (v s))‖^2 := by
  rw [residue_sum];simp only [ip_residue,chi,base,ZMod.natCast_zmod_val]

variable {ι : Type*}
theorem one {Q n : ℕ} [NeZero Q] (np : 0<n) (div : n∣Q) (A : Mat) (det : A.det≠0)
    {α β : Type*} (U : Finset α) (V : Finset β) (x : α→Vec) (y : β→Vec) (a : α→ℂ) (b : β→ℂ)
    (px : ∀ s∈U,content (x s)=1) (py : ∀ t∈V,content (y t)=1)
    (P : ι→Poly) (level : ι→ℕ) (val : ι→ℤ) (levels : ∀ i,level i∣Q) :
    ‖∑ s∈U,∑ t∈V,if good A n P level val (x s) (y t) then a s*b t else 0‖ ≤
      (A.det.natAbs:ℝ)^4/(2*(n:ℝ)^2)*
      ((∑ w∈residues Q,‖∑ s∈U,a s*ip (Q,w) (x s)‖^2)+
       (∑ w∈residues Q,‖∑ t∈V,b t*ip (Q,w) (y t)‖^2)) := by
  let ρ := kernel (Q:=Q) A n P level val
  have un (r s) : ‖ρ r s‖≤1 := by dsimp only [ρ,kernel];split <;> simp
  have at_pts (s t) := at_rows div A P level val levels (x s) (y t)
  have inc (s) (_hs : s∈U) (t) (_ht : t∈V) (w : ρ (residue Q (x s)) (residue Q (y t))≠0) :
      minors n (A *ᵥ x s) (A *ᵥ y t) := by
    dsimp only [ρ] at w;rw [at_pts] at w;split at w
    · rename_i h;exact h.1
    · contradiction
  have h := bound np div A det U V x y a b px py ρ un inc
  dsimp only [ρ] at h;simp only [at_pts,ite_mul,one_mul,zero_mul] at h
  rw [spectrum,spectrum];exact h

variable {K : Type*} [Field K] [NumberField K] {J : NZ K}
def primitiveSet (U : Finset (idealSet K J)) := U.filter fun s => Primitive (represented K J s)

def fixedSum (n : ℕ) (A : Mat) (e : J.val ≃ₗ[ℤ] Vec) (U V : Finset (idealSet K J))
    (a b : idealSet K J→ℂ) (P : ι→Poly) (level : ι→ℕ) (val : ι→ℤ) :=
  ∑ s∈primitiveSet U,∑ t∈primitiveSet V,if good A n P level val (coordinates e s) (coordinates e t) then a s*b t else 0

theorem comparison {c : ℕ} (cp : 0<c) (T : Finset (ℕ×ℕ)) (positive : ∀ p∈T,0<p.1*p.2)
    (A : Mat) (det : A.det≠0) (e : J.val ≃ₗ[ℤ] Vec) (U V : Finset (idealSet K J))
    (a b : idealSet K J→ℂ) (P : (ℕ×ℕ)→ι→Poly) (level : (ℕ×ℕ)→ι→ℕ) (val : (ℕ×ℕ)→ι→ℤ)
    (levels : ∀ p∈T,∀ i,level p i∣c*(p.1*p.2)) :
    (∑ p∈T,‖fixedSum (p.1*p.2) A e U V a b (P p) (level p) (val p)‖)≤
      (A.det.natAbs:ℝ)^4/2*(classPairs c T e U a+classPairs c T e V b) := by
  have prim (s : idealSet K J) (S : Finset (idealSet K J)) (hs : s∈primitiveSet S) :
      content (coordinates e s)=1 := (primitive_iff e s).1 (mem_filter.1 hs).2
  unfold classPairs;rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum;intro p hp
  let n := p.1*p.2
  let : NeZero (c*n) := ⟨(Nat.mul_pos cp (positive p hp)).ne'⟩
  have h := one (Q:=c*n) (positive p hp) (dvd_mul_left ..) A det (primitiveSet U) (primitiveSet V)
    (coordinates e) (coordinates e) a b (fun s hs => prim s U hs) (fun s hs => prim s V hs)
    (P p) (level p) (val p) (levels p hp)
  apply h.trans_eq
  dsimp only [primitiveSet,n]
  ring

#print axioms comparison
#print axioms one
end ThreeCubesResearch.HBMTranslatedIndexedClassPairs
