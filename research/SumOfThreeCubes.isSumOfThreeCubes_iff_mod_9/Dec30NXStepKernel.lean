import Dec30NXStepLinear

/-! Solving the homogeneous linear system by the dimension inequality. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {a b t d : ℕ}

theorem kernel (f : F[X]) (k : ℕ) (ε : F) (j : f.natDegree≤d)
    (r : t*(a+b+t*d+1)<2*a*b) :
    ∃ c : Grid F a b, c≠0 ∧ ∀ l : ℕ, l<t → condition f k ε l c=0 := by
  let L := system f k ε a b t (a+b+t*d+1)
  have u : LinearMap.ker L≠⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Grid,Slot,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin]
    rw [show a*b+a*b=2*a*b by ring]
    exact r
  obtain ⟨c,v,g⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u
  have e := LinearMap.mem_ker.mp v
  refine ⟨c,g,?_⟩
  intro l w
  ext q
  by_cases i : q<a+b+t*d+1
  · exact congrFun e (⟨l,w⟩,⟨q,i⟩)
  rw [coeff_zero]
  apply coeff_eq_zero_of_natDegree_lt
  have z := condition_degree f k ε (⟨l,w⟩:Fin t) c
  have p := Nat.mul_le_mul_left t j
  exact lt_of_le_of_lt z (by omega)

#print axioms kernel

end Step

end ThreeCubesResearch.NX
