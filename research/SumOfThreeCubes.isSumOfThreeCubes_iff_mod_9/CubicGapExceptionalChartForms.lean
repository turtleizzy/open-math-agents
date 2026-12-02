import CubicGapExceptionalTangentIrreducible
import CubicGapEvaluationBasis

/-! Integral binary coefficients of the diagonal-node tangent chart and
the coprimalities used by the crossed-chord eliminant. -/
namespace ThreeCubesResearch.CubicGapExceptionalChartForms
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalNodalChord
open CubicGapCrossedGeometry CubicGapExceptionalCubicCriteria Polynomial

def forms (a b c d k : ℤ) (O U V : Point ℤ) : Coefficients :=
  ![fun i => a*O i+U i,fun i => b*O i+V i,fun i => c*O i-k*U i,fun i => d*O i-k*V i]

theorem atPoint {K : Type*} [CommRing K] (a b c d k : ℤ) (O U V : Point ℤ) (s t : K) :
    chart (forms a b c d k O U V) s t =point (a:K) b c d k (fun i => (O i:K))
      (fun i => (U i:K)) (fun i => (V i:K)) s t := by
  funext i
  change ((a*O i+U i:ℤ):K)*s^3+((b*O i+V i:ℤ):K)*s^2*t+((c*O i-k*U i:ℤ):K)*s*t^2+
      ((d*O i-k*V i:ℤ):K)*t^3 =
    cubic (a:K) b c d s t*O i+(s^2-(k:K)*t^2)*(s*U i+t*V i)
  dsimp [cubic]
  push_cast; ring

theorem last {K : Type*} [CommRing K] (a b c d k : ℤ) (O U V : Point ℤ) (s t : K)
    (uz : U 3=0) (vz : V 3=0) : chart (forms a b c d k O U V) s t 3=(O 3:K)*cubic (a:K) b c d s t := by
  rw [atPoint]; dsimp [point]; simp [uz,vz,mul_comm]

theorem copied (a b c d k : ℤ) (O U V : Point ℤ) (uz : U 3=0) (vz : V 3=0) (on : O 3≠0)
    (an : a≠0) (irr : Irreducible (P a b c d)) (i : Fin 3) (nn : U i.castSucc≠0 ∨ V i.castSucc≠0) :
    IsCoprime (chart (forms a b c d k O U V) (X:ℚ[X]) 1 3)
      (chart (forms a b c d k O U V) (X:ℚ[X]) 1 i.castSucc) := by
  let r := i.castSucc
  let F := P a b c d
  let q : ℚ[X] := X^2-(k:ℚ[X])
  let g : ℚ[X] := C (U r:ℚ)*X+C (V r:ℚ)
  have az : (a:ℚ)≠0 := by exact_mod_cast an
  have deg : F.natDegree=3 := by dsimp [F,P,cubic]; compute_degree!
  have dq : q.natDegree=2 := by dsimp [q]; compute_degree!
  have dg : g.natDegree≤1 := by dsimp [g]; compute_degree
  have qn : q≠0 := fun h => by rw [h,natDegree_zero] at dq; contradiction
  have gn : g≠0 := by
    intro h
    rcases nn with un|vn
    · have h₁ := congrArg (fun p : ℚ[X] => p.coeff 1) h
      change (U r)≠0 at un; apply un
      simp only [g,coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_zero] at h₁
      norm_num at h₁; exact h₁
    · have h₀ := congrArg (eval 0) h
      change (V r)≠0 at vn; apply vn
      simpa [g] using h₀
  have cc : IsCoprime F (q*g) := ((irr.isCoprime_or_dvd q).resolve_right
    (fun h => by have z := natDegree_le_of_dvd h qn; change F.natDegree≤_ at z; omega)).mul_right
    ((irr.isCoprime_or_dvd g).resolve_right (fun h => by have z := natDegree_le_of_dvd h gn; change F.natDegree≤_ at z; omega))
  have en : (O 3:ℚ)≠0 := by exact_mod_cast on
  have unit : IsUnit (O 3:ℚ[X]) := by
    rw [←C_eq_intCast]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr en)
  rw [last _ _ _ _ _ _ _ _ _ _ uz vz,atPoint]
  change IsCoprime ((O 3:ℚ[X])*F)
    (F*(O r:ℚ[X])+(X^2-(k:ℚ[X])*1^2)*(X*(U r:ℚ[X])+1*(V r:ℚ[X])))
  simp only [one_pow,mul_one,one_mul]
  have e : X*(U r:ℚ[X])+(V r:ℚ[X])=g := by simp [g,C_eq_intCast,mul_comm]
  rw [e]
  apply (isCoprime_mul_unit_left_left unit _ _).mpr
  obtain ⟨l,m,h⟩ := cc
  refine ⟨l-m*(O r:ℚ[X]),m,?_⟩
  change (l-m*↑(O r))*F+m*(F*↑(O r)+q*g)=1
  linear_combination h

#print axioms copied
end ThreeCubesResearch.CubicGapExceptionalChartForms
