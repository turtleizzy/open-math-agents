import CubicGapExceptionalBadDirections

/-! Finite endpoint directions of old and crossed-chord poles. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalPolePartners
open CubicPath CubicGapCrossedGeometry CubicGapCrossedReturn CubicGapBoundaryRays

def chordDen {K : Type*} [CommRing K] (F : Coefficients) (n : ℤ) (σ : Perm) (u v x y : K) : K :=
  chord (n:K) (chart F u v) (permute σ (chart F x y)) 3

theorem chartScale {K : Type*} [CommRing K] (F : Coefficients) (h x y : K) :
    chart F (h*x) (h*y)=scale (h^3) (chart F x y) := by
  funext i; dsimp [chart,scale,TangentPencil.atBinary]; ring

theorem permScale {K : Type*} [CommRing K] (a : K) (σ : Perm) (P : Point K) :
    permute σ (scale a P)=scale a (permute σ P) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · change permute σ (scale a P) 3=a*permute σ P 3; simp [scale]
  · simp [scale]

theorem chordScale {K : Type*} [CommRing K] (F : Coefficients) (n : ℤ) (σ : Perm) (u v x y m l : K) :
    chordDen F n σ (m*u) (m*v) (l*x) (l*y)=m^6*l^6*chordDen F n σ u v x y := by
  dsimp only [chordDen]
  rw [chartScale,chartScale,permScale]
  dsimp [chord,mix,scale]; ring

abbrev Rays (F : Coefficients) (n : ℤ) := ∀ (L : Type) [Field L] [CharZero L] (α : L),
  chart F α 1 3=0 → ∀ σ : Perm,
    ray F n 1 0 1 0 σ α≠0 ∧ ray F n 1 0 (-1) 0 σ α≠0

theorem rootMem {K : Type} [Field K] [CharZero K] (F : Coefficients) (top : F 0 3≠0)
    (u : K) (root : chart F u 1 3=0) : u∈algebraicClosure ℚ K := by
  let P : Polynomial ℚ := chart F Polynomial.X 1 3
  have topQ : (F 0 3:ℚ)≠0 := by exact_mod_cast top
  have deg : P.natDegree=3 := by
    dsimp [P,chart,TangentPencil.atBinary]; push_cast; compute_degree!
  apply mem_algebraicClosure_iff.mpr
  refine ⟨P,fun h => by rw [h,Polynomial.natDegree_zero] at deg; contradiction,?_⟩
  simpa [P,chart,TangentPencil.atBinary] using root

theorem affine_partners {K : Type} [Field K] [CharZero K] (F : Coefficients) (n : ℤ)
    (top : F 0 3≠0) (finite : Rays F n) (u v : K) (σ : Perm)
    (old : chart F u 1 3 * chart F v 1 3=0) (new : chordDen F n σ u 1 v 1=0) :
    u∈algebraicClosure ℚ K ∧ v∈algebraicClosure ℚ K := by
  by_cases same : u=v
  · subst v
    have root := rootMem F top u (by rcases mul_eq_zero.mp old with h|h <;> exact h)
    exact ⟨root,root⟩
  let m := 2/(u-v)
  have mn : m≠0 := div_ne_zero (by norm_num) (sub_ne_zero.mpr same)
  let z := m*u-1
  have left : z+(1:ℤ)=m*u := by simp [z]
  have right : z-(1:ℤ)=m*v := by dsimp [z,m]; push_cast; field_simp; ring
  have hh (w : K) : chart F (m*w) m 3=m^3*chart F w 1 3 := by
    simpa only [mul_one,scale] using congrFun (chartScale F m w 1) 3
  have ho : inputs F 1 0 z m=0 := by
    simp only [inputs,Int.cast_zero,add_zero,sub_zero,left,right,hh]
    linear_combination m^6 * old
  have hn : output F n 1 0 z m σ=0 := by
    change chordDen F n σ (z+(1:ℤ)) (m+(0:ℤ)) (z-(1:ℤ)) (m-(0:ℤ))=0
    simp only [Int.cast_zero,add_zero,sub_zero,left,right]
    simpa only [mul_one,new,mul_zero] using chordScale F n σ u 1 v 1 m m
  obtain ⟨hz,hm⟩ := coordinates_from_rays F n 1 0 top (by simpa using finite) K z m σ ho hn
  let L := algebraicClosure ℚ K
  constructor
  · have mem := L.div_mem (L.add_mem hz (L.intCast_mem 1)) hm
    rwa [left,mul_div_cancel_left₀ _ mn] at mem
  · have mem := L.div_mem (L.sub_mem hz (L.intCast_mem 1)) hm
    rwa [right,mul_div_cancel_left₀ _ mn] at mem

#print axioms affine_partners
end ThreeCubesResearch.CubicGapExceptionalPolePartners
