import Dec30LadderDiv
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! At these scales the divisibility exceeds the archimedean determinant bound. -/
namespace ThreeCubesResearch.Ladder

open Matrix

variable {b X l u t i : ℕ} {c x y : ℤ}

structure Small (b X : ℕ) (d : Sample) : Prop where
  hx : |d.x|≤(X:ℤ)^(side b+1)
  hy : |d.y|≤(X:ℤ)^(side b+1)
  hg : |d.g|≤(X:ℤ)^(cap b+3)
  hk : |d.k|≤(X:ℤ)^(cap b+3+2*m b)

theorem term_bound (h : i≤ t) (a : |c|≤(X:ℤ)^l)
    (p : |x|≤(X:ℤ)^u) (q : |y|≤(X:ℤ)^u) :
    |term c x y t i|≤(X:ℤ)^(l+u*t) := by
  rw [term,abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc,pow_add,pow_mul]
  apply mul_le_mul a _ (by positivity) (by positivity)
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) p (t-i))
    (pow_le_pow_left₀ (abs_nonneg _) q i) (by positivity) (by positivity)).trans
  rw [←pow_add,Nat.sub_add_cancel h]

theorem cell_bound (p : 0< b) (z : 1≤ X) {d : Sample} (f : Small b X d) (i : Index (order b)) :
    |row (order b) d i|≤(X:ℤ)^(cell b) := by
  obtain ⟨e,k,_⟩ := cell_size p
  cases i with
  | inl j =>
    rw [←e]
    exact term_bound (by omega) f.hg f.hx f.hy
  | inr j =>
    exact (term_bound (by omega : j.val≤ order b-1) f.hk f.hx f.hy).trans
      (pow_le_pow_right₀ (by omega) k)

theorem det_zero (p : 0< b) (z : (order b+1+order b).factorial< X)
    {r s : ℤ} (d : Index (order b) → Sample)
    (u : ∀ i, Along ((X:ℤ)^(depth b)) r s (d i)) (v : ∀ i, Small b X (d i)) :
    (of (fun i => row (order b) (d i))).det=0 := by
  have xp : 1≤(X:ℤ) := by omega
  have w := cell_size p
  let M := of (fun i => row (order b) (d i))
  have f := Matrix.det_le (A:=M) (abv:=AbsoluteValue.abs) (x:=(X:ℤ)^(cell b))
    (fun i j => cell_bound p (by omega) (v i) j)
  rw [AbsoluteValue.abs_apply,nsmul_eq_mul,←pow_mul,show Fintype.card (Index (order b))=
    order b+1+order b by simp [Index]] at f
  have bound : |M.det| <((X:ℤ)^(depth b))^(order b*(order b+1)) := by
    apply f.trans_lt
    apply (mul_lt_mul_of_pos_right (show ((order b+1+order b).factorial:ℤ)< X by exact_mod_cast z)
      (by positivity)).trans_le
    rw [←pow_succ',←pow_mul]
    exact pow_le_pow_right₀ xp w.2.2
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (det_dvd d u)
  apply Int.ofNat_lt.mp
  rw [Int.natCast_natAbs,Int.natCast_natAbs]
  exact bound.trans_le (le_abs_self _)

#print axioms det_zero

end ThreeCubesResearch.Ladder
