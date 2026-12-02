import CubicGapExceptionalPolarGerm
import Mathlib

/-! At arbitrary archimedean and nonarchimedean places, the midpoint
direction, shift direction and normalized displacement specialize to the
desired boundary datum on an actual parametrized point of the moving cubic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalGermPatch
open CubicGapExceptionalContraction CubicGapExceptionalParametrization CubicGapExceptionalPolarGerm
open Filter Topology Set
variable {K : Type*} [NontriviallyNormedField K]

def patch (X : Fin 4→K) : K×K×K := (X 1/X 0,X 2/X 3,X 3/X 0)
def allowed (D : Set (K×K×K)) : Set (Fin 4→K) := {X | X 0≠0 ∧ X 3≠0 ∧ patch X∈D}

theorem isOpen_allowed (D : Set (K×K×K)) (op : IsOpen D) : IsOpen (allowed D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨a,b,c⟩
  have cont : ContinuousAt patch x := by unfold patch; fun_prop (disch := assumption)
  filter_upwards [(continuous_apply 0).continuousAt.eventually_ne a,
    (continuous_apply 3).continuousAt.eventually_ne b,cont (op.mem_nhds c)] with y hy₀ hy₃ hy
  exact ⟨hy₀,hy₃,hy⟩

theorem hit (a b c d k x y s t : K) (null : polar a b c d s t x y=0)
    (reg : scalar a b c d k x y s t 0≠0) (xn : x≠0) (tn : t≠0)
    (D : Set (K×K×K)) (op : IsOpen D) (mem : (y/x,s/t,0)∈D) :
    ((retr a b c d k) ⁻¹' allowed D).Nonempty := by
  let q := normalized a b c d k x y s t
  have eq₀ := normalized_zero a b c d k x y s t
  let Z := scalar a b c d k x y s t 0
  have base (i : Fin 4) : q 0 i=Z*(![x,y,s,t] : Fin 4→K) i := congrFun eq₀ i
  have nz₀ : q 0 0≠0 := (base 0).symm ▸ mul_ne_zero reg xn
  have nz₃ : q 0 3≠0 := (base 3).symm ▸ mul_ne_zero reg tn
  have cq (i : Fin 4) : Continuous (fun e => q e i) :=
    (continuous_apply i).comp (continuous_normalized ..)
  let data (e : K) : K×K×K := (q e 1/q e 0,q e 2/q e 3,e*q e 3/q e 0)
  have cg : ContinuousAt data 0 := by
    exact ((cq 1).continuousAt.div (cq 0).continuousAt nz₀).prodMk
      (((cq 2).continuousAt.div (cq 3).continuousAt nz₃).prodMk
        ((continuousAt_id.mul (cq 3).continuousAt).div (cq 0).continuousAt nz₀))
  have e0 : data 0=(y/x,s/t,0) := by
    simp [data,base,Z,reg,mul_div_mul_left]
  have good : ∀ᶠ e in 𝓝 (0:K), q e 0≠0 ∧ q e 3≠0 ∧ data e∈D :=
    ((cq 0).continuousAt.eventually_ne nz₀).and (((cq 3).continuousAt.eventually_ne nz₃).and
      (cg (op.mem_nhds (e0.symm ▸ mem))))
  have ene : ∀ᶠ e : K in 𝓝[≠] (0:K), e≠0 := self_mem_nhdsWithin
  obtain ⟨e,ez,f,g,h⟩ := (ene.and (good.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨input x y s t e,?_⟩
  change retr a b c d k (input x y s t e)∈allowed D
  rw [recovery _ _ _ _ _ _ _ _ _ _ null]
  change q e 0≠0 ∧ e*q e 3≠0 ∧ (q e 1/q e 0,e*q e 2/(e*q e 3),e*q e 3/q e 0)∈D
  rw [mul_div_mul_left _ _ ez]
  exact ⟨f,mul_ne_zero ez g,h⟩

#print axioms hit
end ThreeCubesResearch.CubicGapExceptionalGermPatch
