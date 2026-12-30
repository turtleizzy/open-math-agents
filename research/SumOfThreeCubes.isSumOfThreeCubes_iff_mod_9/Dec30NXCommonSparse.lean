import Dec30NXCommonExtend

/-! An independent exponent schedule for every finite prefix of every bounded-width array. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] {X : ι → ℕ → Eis} {d e : ℕ → ℕ} {n : ℤ} {p j : ℕ}

theorem power_near {Y : Eis} {k : ℕ} (h : IsCoprime (Y^j).norm (p:ℤ)) (hp : 0<p) (b : p≤k)
    (e : period k∣j) : EqE ((p:ℤ)^12) 1 (Y^j) := by
  cases j with
  | zero => rw [pow_zero];exact EqE.refl _ _
  | succ j =>
    rw [map_pow,pow_succ] at h
    exact periodic h.of_mul_left_right hp b e

theorem sparse_product (nz : n≠0) (v : ∀ j, width (fun i => (X i j).norm)≤d j)
    (q : ∀ j, scale n d j∣e j) (r : ℕ) : Sparse n (partialProduct X e r) := by
  induction r with
  | zero => rw [show partialProduct X e 0=(fun _ => 1) by funext; simp [partialProduct]]
            exact sparse_one n
  | succ r ih =>
    have l := Nat.add_le_add_right (width_partialProduct v e (r+1)) 1
    rw [show partialProduct X e (r+1)=(fun i => partialProduct X e r i*(X i r)^(e r)) by
      funext i; exact Finset.prod_range_succ _ _] at l ⊢
    refine extend (r:=volume d (r+1)+1) (U:=partialProduct X e r)
      (V:=fun i => (X i r)^(e r)) ih ?_ l nz
    exact fun p hp b h i => power_near (h i) hp.out.pos b (q r)

#print axioms sparse_product

end Common

end ThreeCubesResearch.NX
