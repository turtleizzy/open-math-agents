import CubicGapExceptionalGeometricSlope
import CubicGapProjectiveParameters

/-! The exceptional conic and all six crossed denominators have one
effective-in-principle common integer shift eliminant. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalSlopeEliminant
open CubicPath CubicGapCrossedGeometry CubicGapCrossedReturn
open CubicGapExceptionalPolePartners CubicGapExceptionalContraction CubicGapExceptionalGeometricSlope
open CubicGapExceptionalLocalGeometry

def old {K : Type*} [CommRing K] (F : Coefficients) (s x y r : K) :=
  chart F (x+r*s) (y+r) 3*chart F (x-r*s) (y-r) 3

def out {K : Type*} [CommRing K] (F : Coefficients) (n : ℤ) (σ : Perm) (s x y r : K) :=
  chordDen F n σ (x+r*s) (y+r) (x-r*s) (y-r)

def eqn {K : Type*} [CommRing K] (a b c d k : ℤ) (s x y r : K) :=
  (k:K)*CubicGapExceptionalContraction.polar (a:K) b c d s 1 x y-r^2*level (a:K) b c d k s 1

section Maps
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
private theorem map_chart (F : Coefficients) (x y : R) :
    φ ∘ chart F x y=chart F (φ x) (φ y) := by funext i; simp [chart,TangentPencil.atBinary]
private theorem map_chord (n : R) (P Q : Point R) :
    φ ∘ chord n P Q=chord (φ n) (φ ∘ P) (φ ∘ Q) := by funext i; simp [chord,mix]
private theorem map_perm (σ : Perm) (P : Point R) :
    φ ∘ permute σ P=permute σ (φ ∘ P) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · change φ (permute σ P 3)=permute σ (φ ∘ P) 3; simp
  · simp
@[simp] theorem map_old (F : Coefficients) (s x y r : R) :
    φ (old F s x y r)=old F (φ s) (φ x) (φ y) (φ r) := by
  simp [old,chart,TangentPencil.atBinary]
@[simp] theorem map_out (F : Coefficients) (n : ℤ) (σ : Perm) (s x y r : R) :
    φ (out F n σ s x y r)=out F n σ (φ s) (φ x) (φ y) (φ r) := by
  have h := congrFun (map_chord φ (n:R) (chart F (x+r*s) (y+r)) (permute σ (chart F (x-r*s) (y-r)))) 3
  simpa only [Function.comp_apply,map_perm,map_chart,map_add,map_sub,map_mul,map_intCast,out,chordDen] using h
@[simp] theorem map_eqn (a b c d k : ℤ) (s x y r : R) :
    φ (eqn a b c d k s x y r)=eqn a b c d k (φ s) (φ x) (φ y) (φ r) := by
  simp [eqn,level,CubicGapExceptionalContraction.polar,map_ofNat]
end Maps

theorem uniform (F : Coefficients) (n a b c d k : ℤ) (top : F 0 3≠0) (finite : Rays F n) (kn : k≠0)
    (apart : ∀ (K : Type) [Field K] [CharZero K], chartApart (K:=K) F a b c d k)
    (gp : gapPoly a b c d k≠0)
    (den : ∀ (K : Type) [Field K] [CharZero K] (u v : K), chart F u v 3=0 ↔ cubic (a:K) b c d u v=0)
    (simple : ∀ (K : Type) [Field K] [CharZero K] (u v : K), (u≠0 ∨ v≠0) → cubic (a:K) b c d u v=0 →
      dx (a:K) b c u v≠0 ∨ dy (b:K) c d u v≠0) :
    ∃ B : Polynomial ℤ, B≠0 ∧ ∀ (K : Type) [Field K] (s x y r : K) (σ : Perm),
       (r≠0 ∨ x≠0 ∨ y≠0) → eqn a b c d k s x y r=0 →
       old F s x y r=0 → out F n σ s x y r=0 → B.eval₂ (Int.castRingHom K) s=0 := by
  let A := MvPolynomial (Fin 4) ℤ
  let S : A := MvPolynomial.X 0
  let X : A := MvPolynomial.X 1
  let Y : A := MvPolynomial.X 2
  let R : A := MvPolynomial.X 3
  let coords : Fin 3→A := ![R,X,Y]
  obtain ⟨B,bn,bound⟩ := CubicGapProjectiveParameters.uniform (old F S X Y R) (eqn a b c d k S X Y R) S
    (fun σ => out F n σ S X Y R) coords (by
      intro K _ _ f σ h j e prim
      have cc : f R≠0 ∨ f X≠0 ∨ f Y≠0 := by
        obtain ⟨i,h⟩ := prim
        fin_cases i <;> simp [coords] at h <;> tauto
      have nz : (k:K)≠0 := by exact_mod_cast kn
      apply (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      apply mem_algebraicClosure_iff.mp
      rw [map_eqn] at e
      rw [map_old] at h
      rw [map_out] at j
      exact shift_mem F n a b c d k top finite nz (apart K) gp (den K) (simple K)
        (f S) (f X) (f Y) (f R) σ cc
        (sub_eq_zero.mp e) h j)
  refine ⟨B,bn,?_⟩
  intro K _ s x y r σ prim e h j
  let f := MvPolynomial.eval₂Hom (Int.castRingHom K) ![s,x,y,r]
  have fs : f S=s := by simp [f,S]
  have fx : f X=x := by simp [f,X]
  have fy : f Y=y := by simp [f,Y]
  have fr : f R=r := by simp [f,R]
  rw [←fs]
  apply bound K f σ
  · simpa only [map_old,fs,fx,fy,fr] using h
  · simpa only [map_out,fs,fx,fy,fr] using j
  · simpa only [map_eqn,fs,fx,fy,fr] using e
  · rcases prim with n|n|n
    · exact ⟨0,by simpa [coords,fr] using n⟩
    · exact ⟨1,by simpa [coords,fx] using n⟩
    · exact ⟨2,by simpa [coords,fy] using n⟩

#print axioms uniform
end ThreeCubesResearch.CubicGapExceptionalSlopeEliminant
