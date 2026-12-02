import IntegerFiberGrid
import FirstPathGridDegree
import FirstPathGridChecks
import FirstPathCongruence

/-! All fourteen first paths have no common coordinate zero, over any
characteristic-zero field with its rational algebra structure. -/
namespace ThreeCubesResearch.UniformProjection
open Polynomial UniformFirstPath FirstPathGridData FirstPathCongruence

set_option maxHeartbeats 2000000 in
private theorem actual_model (j : Fin 14) (n : ℤ) : model n j=actual n j 1 := by
  rfl

private theorem eval_model (j : Fin 14) (x : ℤ) (i : Fin 4) :
    (actual (X:ℤ[X]) j 1 i).eval x=actual x j 1 i := by
  have h := congrFun (actual_map (evalRingHom x) (X:ℤ[X]) 1 j) i
  simpa using h

private theorem inj_nodes (j : Fin 14) :
    Function.Injective (fun i : Fin (bound j+1) => node j i.val) := by
  intro a b e
  have hs : spacing j≠0 := by unfold spacing; split <;> decide
  have ha : offset j a.val<256 := Nat.mod_lt _ (by decide)
  have hb : offset j b.val<256 := Nat.mod_lt _ (by decide)
  have e' := mul_left_cancel₀ hs (Int.add_left_cancel e :
    spacing j*(256*(a.val:ℤ)+(offset j a.val:ℤ))=spacing j*(256*(b.val:ℤ)+(offset j b.val:ℤ)))
  apply Fin.ext
  omega

private theorem small (j : Fin 14) (t : Fin (bound j+1)) (d : ℤ)
    (dv : ∀ i, d∣(actual (X:ℤ[X]) j 1 i).eval (node j t.val)) :
    |d|≤(allowance j:ℤ) := by
  have dt (i : Fin 4) : d∣actual (node j t.val) j 1 i := eval_model j _ i ▸ dv i
  have dn (i : Fin 4) : d.natAbs∣(actual (node j t.val) j 1 i).natAbs := Int.natAbs_dvd_natAbs.mpr (dt i)
  have dg : d.natAbs∣measured j t.val := by
    unfold measured
    rw [actual_model]
    exact Nat.dvd_gcd (Nat.dvd_gcd (dn 0) (dn 1)) (Nat.dvd_gcd (dn 2) (dn 3))
  obtain ⟨hm,hu⟩ := all_nodes j t
  have hz := (Nat.le_of_dvd hm dg).trans hu
  simpa only [Int.natCast_natAbs] using (Nat.cast_le (α:=ℤ)).2 hz

/-- All coordinates cannot vanish simultaneously in the cubic parameter
of the normalized model. -/
theorem actual_base_free {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (j : Fin 14) (z : K) : ∃ i : Fin 4, actual z j 1 i≠0 := by
  classical
  let F := actual (X:ℤ[X]) j 1
  have hn : ∃ i, F i≠0 := by
    have h0 : ∀ a : Fin 14, ∃ i : Fin 4, actual (0:ℤ) a 1 i≠0 := by decide +kernel
    obtain ⟨i,hi⟩ := h0 j
    exact ⟨i,fun h => hi ((eval_model j 0 i).symm.trans (by change (F i).eval 0=0; rw [h,eval_zero]))⟩
  have never := IntegerFiberGrid.no_common_root F hn (fun G hG => by
    obtain ⟨i,hi⟩ := hn
    have hdeg := (natDegree_le_of_dvd (hG i) hi).trans (FirstPathGridDegree.degrees j i)
    apply IntegerFiberGrid.degree_zero_of_grid F G hG _ (inj_nodes j)
      (B:=(allowance j:ℤ)) (L:=spacing j)
    · unfold allowance spacing; split <;> decide
    · intro a b
      unfold node
      exact (Int.modEq_iff_dvd).2 ⟨256*(b.val:ℤ)+(offset j b.val:ℤ)-
        (256*(a.val:ℤ)+(offset j a.val:ℤ)),by ring⟩
    · exact small j
    · simpa using hdeg) z
  obtain ⟨i,hi⟩ := never
  have ev := congrFun (actual_map (aeval z : ℤ[X] →ₐ[ℤ] K).toRingHom (X:ℤ[X]) 1 j) i
  refine ⟨i,fun hz => hi ?_⟩
  change aeval z (actual (X:ℤ[X]) j 1 i)=0
  simpa [hz] using ev

/-- No first curve has any affine base point. -/
theorem first_base_free {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (j : Fin 14) (x : K) : ∃ i : Fin 4, first j x i≠0 := by
  by_cases hx : x=0
  · subst x
    have h0 : ∀ a : Fin 14, ∃ i : Fin 4, first a (0:ℤ) i≠0 := by decide +kernel
    obtain ⟨i,hi⟩ := h0 j
    have ev := congrFun (first_map (Int.castRingHom K) j 0) i
    exact ⟨i,fun h => hi (Int.cast_injective (α:=K) (by rw [Int.cast_zero]; simpa [h] using ev))⟩
  · obtain ⟨i,hi⟩ := actual_base_free j (x^3)
    have eq : twist x (actual (x^3) j 1)=first j x := by simpa using twist_actual x 1 j
    rw [←eq]
    refine ⟨i,?_⟩
    fin_cases i <;> first | exact hi | exact mul_ne_zero hx hi

#print axioms first_base_free
end ThreeCubesResearch.UniformProjection
