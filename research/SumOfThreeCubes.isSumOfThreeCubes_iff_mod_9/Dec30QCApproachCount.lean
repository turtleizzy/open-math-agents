import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-! An explicit set of monomials of bidegree (5900,5375) and the dimension of the two sets of jet conditions. -/
namespace ThreeCubesResearch.QC

namespace Approach

abbrev Labels := Fin 3 × Fin 2 × Fin 2 × Fin 737 × Fin 6849
abbrev Conditions :=
  (Fin 27 × Fin (2000*2001/2)) ⊕ (Fin 6 × Fin (1475*1476/2))

def powers (w : Labels) : ℕ × ℕ × ℕ × ℕ :=
  let a : ℕ := w.1
  let j : ℕ := w.2.1
  let e : ℕ := w.2.2.1
  let i : ℕ := w.2.2.2.1
  let q : ℕ := w.2.2.2.2
  if q < 2688+i then (a,j,2*i+e,q)
  else (a,j,2*(1473-i)+e,q-(2688+i))

theorem powers_bound (w : Labels) :
    let (a,j,l,k) := powers w
    a<3 ∧ j<2 ∧ a+j+2*l ≤ 5900 ∧ j+2*k ≤ 5375+l := by
  rcases w with ⟨a,j,e,i,q⟩
  unfold powers
  simp only
  split <;> simp only <;> omega

theorem powers_injective : Function.Injective powers := by
  rintro ⟨a,j,e,i,q⟩ ⟨A,J,E,I,Q⟩ h
  simp only [powers] at h
  split at h <;> split at h <;>
    simp only [Prod.mk.injEq,Fin.ext_iff] at h ⊢ <;> omega

theorem count :
    Fintype.card Labels=60572556 ∧ Fintype.card Conditions=60558300 := by
  simp only [Labels,Conditions,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
  decide

theorem interpolate {K : Type*} [Field K] (L : (Labels → K) →ₗ[K] (Conditions → K)) :
    ∃ a, a≠0 ∧ L a=0 := by
  have h : Module.finrank K (Conditions → K)<Module.finrank K (Labels → K) := by
    rw [Module.finrank_pi,Module.finrank_pi,count.1,count.2]
    decide
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) h)
  exact ⟨a,hne,LinearMap.mem_ker.mp ha⟩

#print axioms powers_bound
#print axioms powers_injective
#print axioms count
#print axioms interpolate

end Approach

end ThreeCubesResearch.QC
