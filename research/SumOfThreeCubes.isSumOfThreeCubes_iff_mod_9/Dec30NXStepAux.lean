import Dec30NXStepKernel

/-! The auxiliary polynomial has controlled degree and vanishes to high order. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

noncomputable def aux (p k : ℕ) (f : F[X]) (c : Grid F a b) :=
  shape p c.1 - shape p c.2 * f^k

theorem aux_bound (p k : ℕ) (f : F[X]) (c : Grid F a b) :
    (aux p k f c).natDegree ≤ a+p*b+k*f.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (shape_bound _ _).trans (by omega)
  exact natDegree_mul_le.trans (Nat.add_le_add (shape_bound _ _) natDegree_pow_le)

theorem aux_ne (u : 2*k+1=p) {f : F[X]} (v : 2*a+f.natDegree<p)
    (z : F) (q : Odd (rootMultiplicity z f)) {c : Grid F a b} (h : c≠0) :
    aux p k f c≠0 := by
  apply distinct u v z q (zero_jet _ _) (zero_jet _ _)
  by_cases x : c.1=0
  · right
    exact shape_ne (by omega) (fun y => h (Prod.ext x y))
  exact .inl (shape_ne (by omega) x)

theorem aux_root (f : F[X]) (c : Grid F a b) {ε x : F} (s : x^p=x)
    (y : (f.eval x)^k=ε) (j : f.eval x≠0) {l : ℕ} (e : condition f k ε l c=0) :
    (derivative^[l] (aux p k f c)).IsRoot x := by
  have r := collapse f 0 l c.1 s
  rw [pow_zero,mul_one,pow_zero,one_mul] at r
  have q := collapse f k l c.2 s
  rw [y] at q
  rw [IsRoot,aux,iterate_derivative_sub,eval_sub,sub_eq_zero]
  apply mul_left_cancel₀ (pow_ne_zero l j)
  rw [r,q,sub_eq_zero.mp e,eval_mul,eval_C]

#print axioms aux_ne
#print axioms aux_root

end Step

end ThreeCubesResearch.NX
