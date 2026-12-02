import SmoothPrimeCancellationMass

namespace ThreeCubesResearch.SmoothPrimeCancellation
open CancellationCounts

/-- Comparison with the full product-triple finite-field count, including the zero row. -/
theorem primitiveRows_add_zero {p : ℕ} [Fact p.Prime] (n : ℤ) :
    primitiveRows p n + (if (n:ZMod p)=0 then 1 else 0) =
      ∑ w : (ZMod p × ZMod p) × ZMod p,
        if w.1.1^3+w.1.2^3+w.2^3=(n:ZMod p) then 1 else 0 := by
  let E : V p ≃ (ZMod p × ZMod p) × ZMod p := {
    toFun := fun d => ((ZMod.finEquiv p (d 0), ZMod.finEquiv p (d 1)), ZMod.finEquiv p (d 2))
    invFun := fun w => ![(ZMod.finEquiv p).symm w.1.1,(ZMod.finEquiv p).symm w.1.2,(ZMod.finEquiv p).symm w.2]
    left_inv := by intro d; funext i; fin_cases i <;> simp
    right_inv := by rintro ⟨⟨x,y⟩,z⟩; simp }
  have cast (a : Fin p) : ZMod.finEquiv p a=(a.val:ZMod p) := by
    cases p with
    | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
    | succ p => exact (Fin.natCast_eq_mk a.isLt).symm
  let Z : ℕ := if (n:ZMod p)=0 then 1 else 0
  have zeroSum : Z = ∑ d : V p, if d=0 then Z else 0 := by simp
  calc
    primitiveRows p n + Z = ∑ d : V p, if sumCubes (fun i => (d i).val) ≡ n [ZMOD (p:ℤ)] then 1 else 0 := by
      unfold primitiveRows
      rw [zeroSum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases z : d=0
      · subst d
        have eq : (0 ≡ n [ZMOD (p:ℤ)]) ↔ (n:ZMod p)=0 := by
          rw [←ZMod.intCast_eq_intCast_iff]; simp [eq_comm]
        simp [sumCubes,Z,eq]
      · simp [z]
    _ = _ := by
      rw [←E.sum_comp (fun w : (ZMod p × ZMod p) × ZMod p =>
        if w.1.1^3+w.1.2^3+w.2^3=(n:ZMod p) then (1:ℕ) else 0)]
      apply Finset.sum_congr rfl
      intro d _
      have iff' : sumCubes (fun i => (d i).val) ≡ n [ZMOD (p:ℤ)] ↔
          (E d).1.1^3+(E d).1.2^3+(E d).2^3=(n:ZMod p) := by
        rw [←ZMod.intCast_eq_intCast_iff]
        simp [E,cast,sumCubes,Fin.sum_univ_three]
      simp only [iff']

#print axioms primitiveRows_add_zero
end ThreeCubesResearch.SmoothPrimeCancellation
