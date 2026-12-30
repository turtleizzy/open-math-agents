import Dec30NXStepPrime

/-! Three coefficient blocks for a prescribed cubic residue. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

abbrev Triple (F : Type*) (a b : ℕ) :=
  (Slot a b → F) × (Slot a b → F) × (Slot a b → F)

noncomputable def constraint (f : F[X]) (k : ℕ) (ε : F) (l : ℕ) (c : Triple F a b) :=
  table f 0 l c.1 + C ε * table f k l c.2.1 + C (ε^2) * table f (2*k) l c.2.2

noncomputable def equations (f : F[X]) (k : ℕ) (ε : F) (a b t d : ℕ) :
    Triple F a b →ₗ[F] (Slot t d → F) where
  toFun c q := (constraint f k ε q.1.val c).coeff q.2.val
  map_add' c c' := by
    funext q
    simp only [constraint,table,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
      add_mul,Finset.sum_add_distrib,mul_add,coeff_add]
    ring
  map_smul' r c := by
    funext q
    simp only [constraint,table,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,coeff_add,coeff_C_mul,finsetSum_coeff,mul_add,mul_assoc]
    rw [mul_left_comm r ε, mul_left_comm r (ε^2)]
    simp only [Finset.mul_sum]

theorem short (f : F[X]) (k : ℕ) (ε : F) (l : ℕ) (c : Triple F a b) :
    (constraint f k ε l c).natDegree ≤ a+b+l*f.natDegree := by
  unfold constraint
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le (table_degree _ _ _ _) ?_)) ?_ <;>
    exact (natDegree_C_mul_le _ _).trans (table_degree _ _ _ _)

theorem solution (f : F[X]) (k : ℕ) (ε : F) (j : f.natDegree≤ d)
    (r : t*(a+b+t*d+1)<3*a*b) :
    ∃ c : Triple F a b, c≠0 ∧ ∀ l : ℕ, l< t → constraint f k ε l c=0 := by
  let L := equations f k ε a b t (a+b+t*d+1)
  have u : LinearMap.ker L≠⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Triple,Slot,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin]
    rw [show a*b+(a*b+a*b)=3*a*b by ring]
    exact r
  obtain ⟨c,v,g⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u
  have e := LinearMap.mem_ker.mp v
  refine ⟨c,g,?_⟩
  intro l w
  ext q
  by_cases i : q< a+b+t*d+1
  · exact congrFun e (⟨l,w⟩,⟨q,i⟩)
  rw [coeff_zero]
  apply coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (short _ _ _ _ _) (by have := Nat.mul_le_mul w.le j; omega)

#print axioms solution

end ThreeCubesResearch.ST
