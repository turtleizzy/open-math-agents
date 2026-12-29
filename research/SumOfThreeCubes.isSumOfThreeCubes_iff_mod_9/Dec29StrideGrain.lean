import Dec29StrideBits

/-! Bounds for degree, evaluation and first derivative under polynomial arithmetic. -/
namespace ThreeCubesResearch.Stride

open Polynomial

structure Grain (h d : ℕ) (P : ℤ[X]) : Prop where
  deg : P.natDegree ≤ d
  size : ∀ {k : ℕ} {x : ℤ}, Bits k x →
    Bits (h+d*k) (P.eval x) ∧ Bits (h+d*k) ((derivative P).eval x)

variable {h l d e : ℕ} {P Q : ℤ[X]}

theorem Grain.mono (p : Grain h d P) (a : h ≤ l) (b : d ≤ e) : Grain l e P := by
  refine ⟨p.deg.trans b,?_⟩
  intro k x hx
  have le := Nat.add_le_add a (Nat.mul_le_mul_right k b)
  exact ⟨((p.size hx).1.mono le),((p.size hx).2.mono le)⟩

theorem Grain.const {x : ℤ} (b : Bits h x) : Grain h 0 (C x) := by
  refine ⟨by simp,?_⟩
  intro k a _
  simp only [Nat.zero_mul,Nat.add_zero,eval_C,derivative_C,eval_zero]
  exact ⟨b,by simp [Bits]⟩

theorem Grain.var : Grain 0 1 X := by
  refine ⟨by simp,?_⟩
  intro k a ha
  simp only [Nat.one_mul,Nat.zero_add,eval_X,derivative_X,eval_one]
  exact ⟨ha,(show Bits 0 1 by norm_num [Bits]).mono (by omega)⟩

theorem Grain.add (p : Grain h d P) (q : Grain l e Q) :
    Grain (max h l+1) (max d e) (P+Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max p.deg q.deg),?_⟩
  intro k a ha
  rw [eval_add,derivative_add,eval_add]
  have le : max (h+d*k) (l+e*k) + 1 ≤ max h l + 1 + max d e*k := by
    have hd := Nat.mul_le_mul_right k (le_max_left d e)
    have he := Nat.mul_le_mul_right k (le_max_right d e)
    omega
  exact ⟨((p.size ha).1.add (q.size ha).1).mono le,
         ((p.size ha).2.add (q.size ha).2).mono le⟩

theorem Grain.neg (p : Grain h d P) : Grain h d (-P) := by
  refine ⟨by simpa using p.deg,?_⟩
  intro k a ha
  rw [eval_neg,derivative_neg,eval_neg]
  exact ⟨(p.size ha).1.neg,(p.size ha).2.neg⟩

theorem Grain.sub (p : Grain h d P) (q : Grain l e Q) :
    Grain (max h l+1) (max d e) (P-Q) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem Grain.mul (p : Grain h d P) (q : Grain l e Q) :
    Grain (h+l+1) (d+e) (P*Q) := by
  refine ⟨(natDegree_mul_le.trans (Nat.add_le_add p.deg q.deg)),?_⟩
  intro k a ha
  rw [eval_mul,derivative_mul,eval_add,eval_mul,eval_mul,Nat.add_mul]
  exact ⟨((p.size ha).1.mul (q.size ha).1).mono (by omega),
    (((p.size ha).2.mul (q.size ha).1).add ((p.size ha).1.mul (q.size ha).2)).mono (by omega)⟩

theorem Grain.sq (p : Grain h d P) : Grain (2*h+1) (2*d) (P^2) := by
  rw [pow_two,two_mul,two_mul]
  exact p.mul p

theorem Grain.cube (p : Grain h d P) : Grain (3*h+2) (3*d) (P^3) := by
  rw [pow_succ]
  exact (p.sq.mul p).mono (by omega) (by omega)

#print axioms Grain.add
#print axioms Grain.mul
#print axioms Grain.cube

end ThreeCubesResearch.Stride
