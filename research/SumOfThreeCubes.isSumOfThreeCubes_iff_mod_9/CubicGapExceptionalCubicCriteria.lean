import CubicGapExceptionalSlopeEliminant

/-! Irreducibility, simple roots and the finite shift eliminant for the
ordinary tangent binary cubic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalCubicCriteria
open Polynomial CubicGapExceptionalContraction CubicGapExceptionalGeometricSlope
open CubicGapExceptionalPolePartners CubicGapExceptionalLocalGeometry CubicGapCrossedGeometry

abbrev P (a b c d : ℤ) : ℚ[X] := cubic (a:ℚ[X]) b c d X 1
abbrev N (k : ℤ) : ℚ[X] := X^2-(k:ℚ[X])
abbrev L (a b c d k : ℤ) : ℚ[X] := slope (a:ℚ[X]) b c d k X 1

theorem gap_coprime {a b c d k : ℤ} (an : a≠0) (irr : Irreducible (P a b c d))
    (linear : L a b c d k≠0) : gapPoly a b c d k≠0 ∧ IsCoprime (P a b c d) (gapPoly a b c d k) := by
  have az : (a:ℚ)≠0 := by exact_mod_cast an
  have deg : (P a b c d).natDegree=3 := by dsimp [P,cubic]; push_cast; compute_degree!
  have dn : (N k).natDegree=2 := by dsimp [N]; push_cast; compute_degree!
  have dl : (L a b c d k).natDegree≤1 := by dsimp [L,CubicGapExceptionalContraction.slope]; push_cast; compute_degree
  have nn : N k≠0 := fun h => by rw [h,natDegree_zero] at dn; contradiction
  have one := (irr.isCoprime_or_dvd (N k)).resolve_right (fun h => by have := natDegree_le_of_dvd h nn; omega)
  have two := (irr.isCoprime_or_dvd (L a b c d k)).resolve_right (fun h => by have := natDegree_le_of_dvd h linear; omega)
  have fact : gapPoly a b c d k= -(N k)*L a b c d k := by
    simpa only [one_pow,mul_one] using bad_input (a:ℚ[X]) b c d k X 1
  rw [fact]
  exact ⟨mul_ne_zero (neg_ne_zero.mpr nn) linear,one.neg_right.mul_right two⟩

theorem root_avoids {K : Type} [Field K] [CharZero K] {f g : ℚ[X]} (cop : IsCoprime f g)
    {x : K} (root : aeval x f=0) : aeval x g≠0 := by
  have val := cop.map (aeval (R:=ℚ) x).toRingHom
  change IsCoprime (aeval x f) (aeval x g) at val
  intro bad
  rw [root,bad] at val; simpa using val

theorem simple {K : Type} [Field K] [CharZero K] {a b c d : ℤ}
    (an : a≠0) (irr : Irreducible (P a b c d)) (x y : K) (nz : x≠0 ∨ y≠0)
    (root : cubic (a:K) b c d x y=0) : dx (a:K) b c x y≠0 ∨ dy (b:K) c d x y≠0 := by
  have az : (a:K)≠0 := by exact_mod_cast an
  have yn : y≠0 := by rintro rfl; rcases nz with nn|nn <;> simp_all [cubic]
  have hom : cubic (a:K) b c d (x/y) 1*y^3=cubic (a:K) b c d x y := by dsimp [cubic]; field_simp
  have rt := (mul_eq_zero.mp (hom.trans root)).resolve_right (pow_ne_zero _ yn)
  have ev : aeval (R:=ℚ) (x/y) (P a b c d)=0 := by simpa [P,cubic] using rt
  have nn := root_avoids irr.separable ev
  left
  intro bad
  apply nn
  have z : dx (a:K) b c (x/y) 1=0 := by
    have eqn : dx (a:K) b c (x/y) 1*y^2=dx (a:K) b c x y := by dsimp [dx]; field_simp
    exact (mul_eq_zero.mp (eqn.trans bad)).resolve_right (pow_ne_zero _ yn)
  simp [P,cubic,dx,derivative_add,derivative_mul,derivative_pow,map_ofNat] at z ⊢
  linear_combination z

theorem apart {K : Type} [Field K] [CharZero K] {F : Coefficients} {a b c d k : ℤ}
    (an : a≠0) (cop : IsCoprime (P a b c d) (gapPoly a b c d k))
    (den : ∀ u v : algebraicClosure ℚ K, chart F u v 3=0 ↔ cubic (a:algebraicClosure ℚ K) b c d u v=0) :
    chartApart (K:=K) F a b c d k := by
  intro x y nz z
  have root := (den x y).mp z
  let T := algebraicClosure ℚ K
  have az : (a:T)≠0 := by exact_mod_cast an
  have yn : y≠0 := by rintro rfl; rcases nz with nn|nn <;> simp_all [cubic]
  have hom : cubic (a:T) b c d (x/y) 1*y^3=cubic (a:T) b c d x y := by dsimp [cubic]; field_simp
  have rt := (mul_eq_zero.mp (hom.trans root)).resolve_right (pow_ne_zero _ yn)
  have ev : aeval (R:=ℚ) (x/y) (P a b c d)=0 := by simpa [P,cubic] using rt
  have nn := root_avoids cop ev
  intro bad
  apply nn
  simp [gapPoly,level,CubicGapExceptionalContraction.polar,cubic,map_ofNat]
  dsimp [level,CubicGapExceptionalContraction.polar,cubic] at bad
  field_simp
  linear_combination -bad

#print axioms gap_coprime
#print axioms simple
#print axioms apart
end ThreeCubesResearch.CubicGapExceptionalCubicCriteria
