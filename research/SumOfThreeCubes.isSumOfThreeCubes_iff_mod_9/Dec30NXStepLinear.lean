import Dec30NXStepCollapse

/-! The linear constraints and the number of coefficients needed for them. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {a b t : ℕ}

abbrev Grid (F : Type*) (a b : ℕ) := (Slot a b → F) × (Slot a b → F)

noncomputable def condition (f : F[X]) (k : ℕ) (ε : F) (l : ℕ) (c : Grid F a b) :=
  table f 0 l c.1 - C ε * table f k l c.2

noncomputable def system (f : F[X]) (k : ℕ) (ε : F) (a b t d : ℕ) :
    Grid F a b →ₗ[F] (Slot t d → F) where
  toFun c q := (condition f k ε q.1.val c).coeff q.2.val
  map_add' c c' := by
    funext q
    simp only [condition,table,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
      add_mul,Finset.sum_add_distrib,mul_add,coeff_sub,coeff_add]
    ring
  map_smul' r c := by
    funext q
    simp only [condition,table,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,coeff_sub,coeff_C_mul,finsetSum_coeff,mul_sub,mul_assoc]
    rw [mul_left_comm r ε]
    simp only [Finset.mul_sum]

theorem table_degree (f : F[X]) (k l : ℕ) (c : Slot a b → F) :
    (table f k l c).natDegree ≤ a+b+l*f.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro e _
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have := jet_degree f k e.1.val l
  omega

theorem condition_degree (f : F[X]) (k : ℕ) (ε : F) (l : Fin t) (c : Grid F a b) :
    (condition f k ε l.val c).natDegree ≤ a+b+t*f.natDegree := by
  unfold condition
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (table_degree _ _ _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ l.isLt.le) _)
  exact ((natDegree_C_mul_le _ _).trans (table_degree _ _ _ _)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ l.isLt.le) _)

#print axioms system
#print axioms condition_degree

end Step

end ThreeCubesResearch.NX
