import CubicGapExceptionalPolarBase
import CubicGapExceptionalPolarDirections

/-! The locally integral midpoint can be chosen with a genuinely
generic polar-null direction on the same canonical tangent pencil. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalGenericBase
open CubicGapExceptionalEveryTargetCenter CubicGapExceptionalStandardForms
open CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry CubicGapExceptionalNullEliminant
open CubicGapExceptionalLocalWindows CubicGapCrossedGeometry Polynomial Topology Filter
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def good (a b d k : ℝ) (P Q : ℝ[X]) (X : Fin 2→ℝ) : Prop :=
  let t := dx a b 0 (X 0) (X 1)
  let s := -dy b 0 d (X 0) (X 1)
  X 0≠0 ∧ t≠0 ∧ P.eval (s/t)≠0 ∧ Q.eval (X 1/X 0)≠0 ∧
     hessian a b 0 d (X 0) (X 1)≠0 ∧ aux a b 0 d k (X 0) (X 1)≠0

theorem good_open (a b d k : ℝ) (P Q : ℝ[X]) : IsOpen {x | good a b d k P Q x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨xn,tn,pn,qn,hn,ln⟩
  let t (X : Fin 2→ℝ) := dx a b 0 (X 0) (X 1)
  let s (X : Fin 2→ℝ) := -dy b 0 d (X 0) (X 1)
  have tc : Continuous t := by dsimp [t,dx]; fun_prop
  have sc : Continuous s := by dsimp [s,dy]; fun_prop
  have hc : Continuous (fun X : Fin 2→ℝ => hessian a b 0 d (X 0) (X 1)) := by dsimp [hessian]; fun_prop
  have lc : Continuous (fun X : Fin 2→ℝ => aux a b 0 d k (X 0) (X 1)) := by dsimp [aux,CubicGapExceptionalContraction.polar]; fun_prop
  have pc := P.continuousAt.comp (sc.continuousAt.div tc.continuousAt tn)
  have c₁ : ContinuousAt (fun y : Fin 2→ℝ => y 1/y 0) x := (continuous_apply 1).continuousAt.div (continuous_apply 0).continuousAt xn
  have qc := Q.continuousAt.comp c₁
  filter_upwards [(continuous_apply 0).continuousAt.eventually_ne xn,tc.continuousAt.eventually_ne tn,
    pc.eventually_ne pn,qc.eventually_ne qn,hc.continuousAt.eventually_ne hn,lc.continuousAt.eventually_ne ln]
    with y h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem good_hit (a b d k : ℝ) (P Q : ℝ[X]) (an : a≠0) (dn : d≠0) (kn : k≠0)
    (pn : P≠0) (qn : Q≠0) : {x | good a b d k P Q x}.Nonempty := by
  obtain ⟨z,t,p,q,h,l⟩ := CubicGapExceptionalPolarDirections.generic a b d k an dn kn P Q pn qn
  exact ⟨![1,z],one_ne_zero,t,p,by simpa using q,h,l⟩

theorem choose {n : ℤ} (hn : n≠0) (W : Ordinary n) (S : Finset Nat.Primes)
    (P Q : ℝ[X]) (pn : P≠0) (qn : Q≠0) :
    ∃ u : Fin 2→ℚ, good (a n W.x W.z) (b n W.x W.y W.z) (d n W.x W.y W.z)
       ((CubicGapExceptionalTangentChart.twist W.x W.y W.z:ℤ):ℝ) P Q (fun i => (u i:ℝ)) ∧
       ∀ p : S, Integral (chart (F n W.x W.y W.z W.e) (u 0:ℚ_[p.1.1]) (u 1:ℚ_[p.1.1])) := by
  open CubicGapExceptionalTangentChart CubicGapExceptionalCubicCriteria in
    obtain ⟨an,irr⟩ := CubicGapExceptionalTangentIrreducible.irreducible (n:=n) (e:=W.e)
      W.nz.1 W.nz.2.2.1 W.distinct.1 W.distinct.2.1 W.distinct.2.2
    have kn : twist W.x W.y W.z≠0 := by
      rw [discriminant,W.on_surface]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr W.nz.1) W.nz.2.1) (pow_ne_zero _ W.nz.2.2.1))
        (mul_ne_zero hn (pow_ne_zero _ W.nz.2.2.2))
    let A := a n W.x W.z
    let B := b n W.x W.y W.z
    let C₀ := c n W.x W.y W.z
    let D := d n W.x W.y W.z
    have az : A≠0 := an
    have irreduc : Irreducible (CubicGapExceptionalCubicCriteria.P A B C₀ D) := irr
    have deg : (CubicGapExceptionalCubicCriteria.P A B C₀ D).natDegree=3 := by
      dsimp [CubicGapExceptionalCubicCriteria.P,cubic]
      compute_degree!
    have nz := irreduc.not_isRoot_of_natDegree_ne_one (by omega) (x:=(0:ℚ))
    have dn : D≠0 := by
      intro zero
      apply nz
      simp [CubicGapExceptionalCubicCriteria.P,cubic,zero]
    apply CubicGapExceptionalPolarBase.build W S _ (good_open ..) (good_hit ..)
    all_goals first | assumption | exact_mod_cast az | exact_mod_cast dn | exact_mod_cast kn

#print axioms choose
end ThreeCubesResearch.CubicGapExceptionalGenericBase
