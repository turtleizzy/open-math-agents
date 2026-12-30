import Dec30STLinear

/-! The cubic auxiliary polynomial and its high multiplicity at matching labels. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

noncomputable def probe (p k : ℕ) (f : F[X]) (c : Triple F a b) :=
  shape p c.1 + shape p c.2.1 * f^k + shape p c.2.2 * f^(2*k)

theorem size_bound (p k : ℕ) (f : F[X]) (c : Triple F a b) :
    (probe p k f c).natDegree ≤ a+p*b+2*k*f.natDegree := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (shape_bound _ _).trans (by omega)
    apply natDegree_mul_le.trans
    apply Nat.add_le_add (shape_bound _ _)
    exact natDegree_pow_le.trans (Nat.mul_le_mul_right _ (by omega))
  exact natDegree_mul_le.trans (Nat.add_le_add (shape_bound _ _) natDegree_pow_le)

theorem dsum (l : ℕ) (f g : F[X]) :
    derivative^[l] (f+g)=derivative^[l] f + derivative^[l] g := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [iterate_succ_apply', ih, map_add]

theorem vanishes (f : F[X]) (c : Triple F a b) {ε x : F} (s : x^p=x)
    (y : (f.eval x)^k=ε) (j : f.eval x≠0) {l : ℕ} (e : constraint f k ε l c=0) :
    (derivative^[l] (probe p k f c)).IsRoot x := by
  have r := collapse f 0 l c.1 s
  rw [pow_zero,mul_one,pow_zero,one_mul] at r
  have q := collapse f k l c.2.1 s
  rw [y] at q
  have h := collapse f (2*k) l c.2.2 s
  rw [show (f.eval x)^(2*k)=ε^2 by rw [mul_comm,pow_mul,y]] at h
  rw [IsRoot,probe,dsum,dsum,eval_add,eval_add]
  apply mul_left_cancel₀ (pow_ne_zero l j)
  rw [mul_add,mul_add,r,q,h,mul_zero]
  simpa only [constraint,eval_add,eval_mul,eval_C,eval_zero] using
    congrArg (Polynomial.eval x) e

#print axioms size_bound
#print axioms vanishes

end ThreeCubesResearch.ST
