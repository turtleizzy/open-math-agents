import Dec30VTVisible

/-! A noncube contributes a nonzero additive mark among two of every three consecutive indices. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset AP CubeDetect WT
open scoped Classical

set_option maxHeartbeats 2200000

noncomputable section

variable {S T : Finset ℕ} {m : ℤ} {p : ℕ}

theorem present : p∈support m ↔ ord p m≠0 := by
  rw [WT.support,mem_filter,ord,ne_eq,ZMod.natCast_eq_zero_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [←Nat.support_factorization,Finsupp.mem_support_iff]
  intro z
  exact h (by rw [z];simp)

theorem not_empty (q : Noncube m) : (support m).Nonempty := by
  by_contra! i
  obtain ⟨a,b,z,x,y⟩ := extract q.ne
  rw [volume,i,prod_empty] at y
  have a₀ : a=1 := Nat.eq_one_of_dvd_one ⟨b,y.symm⟩
  rw [a₀,one_mul] at y
  rw [a₀,y] at x
  simp only [one_pow,one_mul] at x
  rcases le_total 0 m with k|k
  · have h : (z:ℤ)^3=m := by
      rw [←Int.natAbs_of_nonneg k,x]
      norm_cast
    exact q z (by exact_mod_cast h)
  have h : (z:ℤ)^3= -m := by
    rw [←Int.natAbs_of_nonneg (neg_nonneg.mpr k),Int.natAbs_neg,x]
    norm_cast
  have l : (z:ℚ)^3= -m := by exact_mod_cast h
  exact q (-(z:ℚ)) (by linear_combination -l)

variable (P : ℕ → Poly)

theorem select_add (v : Coding P (T ∪ support m)) (z : Noncube m)
    (h : Disjoint T (support m)) :
    (num P (T ∪ support m) m).natTrailingDegree=(num P (support m) m).natTrailingDegree := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T y ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union] at v ⊢
    have w : p∉T ∪ support m := by simp [y,h.1]
    have k : ord p m=0 := not_ne_iff.mp (mt present.mpr h.1)
    have a := v.zero p (mem_insert_self ..)
    obtain ⟨r,u⟩ := not_empty z
    have d := restrict P v (subset_insert p (T ∪ support m))
    have l := visible P d (mem_union_right T u) (present.mp u)
    rw [expand P _ m w,k,map_zero,zero_mul,zero_mul,zero_add,
      natTrailingDegree_mul (nonzero a) l,natTrailingDegree_eq_zero.mpr (.inr a),zero_add]
    exact ih d h.2

theorem located (v : Coding P S) (z : Noncube m) (h : support m ⊆ S) :
    ∃ i : ℕ, i<cost P (support m) ∧ ¬3∣i+1 ∧ (num P S m).coeff i≠0 := by
  obtain ⟨p,u⟩ := not_empty z
  have y := visible P v (h u) (present.mp u)
  refine ⟨_,?_,index P S m v.zero y,coeff_natTrailingDegree_ne_zero.mpr y⟩
  have k : (S \ support m) ∪ support m=S := sdiff_union_of_subset h
  have e := select_add P (T:=S \ support m) (by rwa [k]) z sdiff_disjoint
  rw [k] at e
  rw [e]
  exact lt_of_le_of_lt (natTrailingDegree_le_natDegree _) (deg_num P (restrict P v h) (not_empty z) m)

def slot (j : ℕ) := j+j/2

theorem compressed (v : Coding P S) (z : Noncube m) (h : support m ⊆ S) :
    ∃ j : ℕ, 3*j<2*cost P (support m) ∧ (num P S m).coeff (slot j)≠0 := by
  obtain ⟨i,x,y,w⟩ := located P v z h
  exact ⟨i-i/3,by omega,by rw [show slot (i-i/3)=i by unfold slot; omega];exact w⟩

#print axioms located
#print axioms compressed

end

end ThreeCubesResearch.VT.Log
