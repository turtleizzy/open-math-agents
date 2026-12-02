import CubicGapExceptionalMovingPlaces
import CubicGapExceptionalPrimitiveShift

/-! A fixed base direction in every prescribed local window yields
infinitely many primitive rational shift directions. Its square Hessian
separates it from each of the nonsquare specializations. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalMovingInfinite
open CubicGapExceptionalContraction CubicGapExceptionalParametrization CubicGapExceptionalPolarGerm
open CubicGapExceptionalGermPatch CubicGapExceptionalAuxiliaryLift CubicGapExceptionalCubicCriteria
open CubicGapExceptionalMovingPlaces CubicGapExceptionalPrimitiveShift
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem diff {K : Type*} [Field K] (a b c d s t u v : K) (tn : t≠0) (vn : v≠0)
    (hs : IsSquare (disc a b c d s t)) (hv : ¬IsSquare (disc a b c d u v)) :
    u/v≠s/t := by
  intro eq
  have h₁ : v/t*s=u := by field_simp at eq ⊢; linear_combination -eq
  have h₂ : v/t*t=v := div_mul_cancel₀ _ tn
  apply hv
  have sq := (square_iff a b c d (v/t) s t (div_ne_zero vn tn)).mpr hs
  rwa [h₁,h₂] at sq

theorem avoid (a b c d k : ℤ) (az : a≠0) (kn : k≠0) (irr : Irreducible (P a b c d))
    (x y s t : ℚ) (xn : x≠0) (tn : t≠0) (null : polar (a:ℚ) b c d s t x y=0)
    (reg : scalar (a:ℚ) b c d k x y s t 0≠0) (sq : IsSquare (disc (a:ℚ) b c d s t))
    (S : Finset Nat.Primes) (D : Set (ℝ×ℝ×ℝ)) (E : (p : S)→Set (ℚ_[p.1.1]×ℚ_[p.1.1]×ℚ_[p.1.1]))
    (op : IsOpen D) (mem : coords x y s t∈D) (fo : ∀ p, IsOpen (E p)) (fm : ∀ p, coords x y s t∈E p)
    (J : Finset ℚ) :
    ∃ W : Fin 4→ℚ, move (a:ℚ) b c d k W=0 ∧ ¬IsSquare (disc (a:ℚ) b c d (W 2) (W 3)) ∧
      W 2/W 3∉J ∧ (fun i => (W i:ℝ))∈allowed D ∧ ∀ p : S, (fun i => (W i:ℚ_[p.1.1]))∈allowed (E p) := by
  classical
  let J₀ := (J.erase (s/t)).image ((↑):ℚ→ℝ)
  let H : Set (ℝ×ℝ×ℝ) := (fun X : ℝ×ℝ×ℝ => X.2.1) ⁻¹' (J₀:Set ℝ)ᶜ
  have ho : IsOpen H := (J₀.finite_toSet.isClosed.isOpen_compl).preimage (continuous_fst.comp continuous_snd)
  have base : coords x y s t∈H := by
    change ((s/t:ℚ):ℝ)∉J₀
    intro h
    obtain ⟨r,memr,eqn⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp memr).1 (Rat.cast_injective (α:=ℝ) eqn)
  obtain ⟨W,h,ns,wr,wf⟩ := simultaneous a b c d k az kn irr x y s t xn tn null reg S (D∩H) E
    (op.inter ho) ⟨mem,base⟩ fo fm
  obtain ⟨w₀,w₃,wd,wh⟩ := wr
  change (W 3:ℝ)≠0 at w₃
  have vn : W 3≠0 := by exact_mod_cast w₃
  refine ⟨W,h,ns,?_,⟨w₀,w₃,wd⟩,wf⟩
  intro memJ
  apply wh
  change (W 2:ℝ)/(W 3:ℝ)∈J₀
  rw [←Rat.cast_div]
  exact Finset.mem_image.mpr ⟨W 2/W 3,Finset.mem_erase.mpr ⟨diff _ _ _ _ _ _ _ _ tn vn sq ns,memJ⟩,rfl⟩

#print axioms avoid
end ThreeCubesResearch.CubicGapExceptionalMovingInfinite
