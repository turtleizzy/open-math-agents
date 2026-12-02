import CubicGapExceptionalProjectivePartners
import CubicGapExceptionalLocalGeometry

/-! Projective input-output incidences on the exceptional conics can occur
only above an algebraic shift parameter over every characteristic-zero field. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalGeometricSlope
open CubicGapCrossedGeometry CubicGapExceptionalPolePartners CubicGapExceptionalProjectivePartners
open CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry Polynomial

abbrev chartApart {K : Type} [Field K] [CharZero K] (F : Coefficients) (a b c d k : ℤ) :=
  ∀ u v : algebraicClosure ℚ K, (u≠0 ∨ v≠0) → chart F u v 3=0 →
    3*(k:algebraicClosure ℚ K)*cubic (a:algebraicClosure ℚ K) b c d u v-
      level (a:algebraicClosure ℚ K) b c d k u v≠0

abbrev gapPoly (a b c d k : ℤ) : ℚ[X] :=
  level (a:ℚ[X]) b c d k X 1 - 3*(k:ℚ[X])*cubic (a:ℚ[X]) b c d X 1

theorem shift_mem {K : Type} [Field K] [CharZero K] (F : Coefficients) (n a b c d k : ℤ)
    (top : F 0 3≠0) (finite : Rays F n) (kn : (k:K)≠0) (apart : chartApart (K:=K) F a b c d k)
    (gp : gapPoly a b c d k≠0)
    (den : ∀ u v : K, chart F u v 3=0 ↔ cubic (a:K) b c d u v=0)
    (simple : ∀ u v : K, (u≠0 ∨ v≠0) → cubic (a:K) b c d u v=0 →
      dx (a:K) b c u v≠0 ∨ dy (b:K) c d u v≠0)
    (s x y r : K) (σ : Perm) (prim : r≠0 ∨ x≠0 ∨ y≠0)
    (conic : (k:K)*CubicGapExceptionalContraction.polar (a:K) b c d s 1 x y=
      r^2*level (a:K) b c d k s 1)
    (old : chart F (x+r*s) (y+r) 3 * chart F (x-r*s) (y-r) 3 = 0)
    (cross : chordDen F n σ (x+r*s) (y+r) (x-r*s) (y-r)=0) :
    s∈algebraicClosure ℚ K := by
  by_cases rz : r=0
  · subst r
    simp only [zero_mul,add_zero,sub_zero] at old
    have p0 : chart F x y 3=0 := by rcases mul_eq_zero.mp old with h|h <;> exact h
    have xy := prim.resolve_left (fun h => h rfl)
    have h := (den x y).mp p0
    have pq := (mul_eq_zero.mp (show (k:K)*CubicGapExceptionalContraction.polar (a:K) b c d s 1 x y=0 by simpa using conic)).resolve_left kn
    obtain ⟨z,zx,zy⟩ := pole_direction xy h pq (simple x y xy h)
    have eqn := congrFun (chartScale F z x y) 3
    have pz : chart F s 1 3=0 := by simpa only [←zx,←zy,CubicPath.scale,p0,mul_zero] using eqn
    exact rootMem F top s pz
  by_cases np : (x+r*s≠0 ∨ y+r≠0) ∧ (x-r*s≠0 ∨ y-r≠0)
  · obtain ⟨A,B⟩ := np
    have comb : exceptional (a:K) b c d k ((x+r*s)+(x-r*s)) ((y+r)+(y-r))
        ((x+r*s)-(x-r*s)) ((y+r)-(y-r))=0 := by
      unfold exceptional level CubicGapExceptionalContraction.polar at *
      linear_combination 8*r*conic
    have h := at_pole F n a b c d k top finite (x+r*s) (y+r) (x-r*s) (y-r) σ A B old cross apart comb
    have div : ((x+r*s)-(x-r*s))/((y+r)-(y-r))=s := by
      rw [show (y+r)-(y-r)=2*r by ring]
      field_simp; ring
    rwa [div] at h
  · push Not at np
    have h := bad_parameter_pair conic prim (by
      by_cases op : x+r*s≠0 ∨ y+r≠0
      · right; simpa only [mul_one] using np op
      · push Not at op; left; simpa only [mul_one] using op)
    apply mem_algebraicClosure_iff.mpr
    refine ⟨gapPoly a b c d k,gp,?_⟩
    simp [gapPoly,level,CubicGapExceptionalContraction.polar,cubic,map_ofNat] at h ⊢
    linear_combination h

#print axioms shift_mem
end ThreeCubesResearch.CubicGapExceptionalGeometricSlope
