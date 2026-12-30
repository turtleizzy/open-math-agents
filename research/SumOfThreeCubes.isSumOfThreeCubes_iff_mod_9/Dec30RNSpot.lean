import Dec30RNProbability

/-! Choosing a cube-root scale with a uniform cost. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

theorem whole (u : 16 ≤ U) {N : ℕ} (n : 0 < N) (w : 4*U*N^3 ≤ q) :
    ∃ k : ℕ, N ≤ k ∧ 4*U*k^3 ≤ q ∧ q ≤ 32*U*k^3 := by
  let P := fun k : ℕ => 4*U*k^3 ≤ q
  have up : 0 < U := by omega
  have f {k : ℕ} (z : P k) : k ≤ q := (Nat.le_self_pow (by decide : 3 ≠ 0) k).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*U)).trans z)
  let k := Nat.findGreatest P q
  have l : N ≤ k := Nat.le_findGreatest (P:=P) (f w) w
  have j : k+1 ≤ 2*k := by omega
  have t : q < 4*U*(k+1)^3 := lt_of_not_ge fun c =>
    Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self k) (f c) c
  refine ⟨k,l,Nat.findGreatest_spec (P:=P) (f w) w,?_⟩
  exact (t.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j _))).trans_eq (by ring)

theorem loss_cap (h : ℕ) (p : 0 < h) :
    ∃ C : ℕ, ∀ q : ℕ, 0 < q → (loss q)^h ≤ C*q := ⟨_,fun _ hq => loss_power p hq⟩

structure Spot (U q k : ℕ) : Prop where
  kp : 0 < k
  lo : 4*U*k^3 ≤ q
  hi : q ≤ 32*U*k^3
  size : scale q (32*k)

theorem choose_spot (u : 16 ≤ U) :
    ∃ T : ℕ, 1 < T ∧ ∀ q, T ≤ q → ∃ k, Spot U q k := by
  obtain ⟨C,h⟩ := loss_cap 96 (by decide)
  let N := (C+1)*(32*U)
  have up : 0 < U := by omega
  have n : 0 < N := by unfold N; positivity
  have z : 1 < 4*U*N^3 := by
    have := Nat.le_mul_of_pos_right (4*U) (pow_pos n 3)
    omega
  refine ⟨_,z,fun q e => ?_⟩
  obtain ⟨k,nk,lo,hi⟩ := whole u n e
  have j : (C+1)*q ≤ k^6 := calc
    _ ≤ (C+1)*(32*U*k^3) := Nat.mul_le_mul_left _ hi
    _ = N*k^3 := by unfold N; ring
    _ ≤ k^3*k^3 := Nat.mul_le_mul_right _ (nk.trans (Nat.le_self_pow (by decide) _))
    _ = _ := by ring
  have le : k ≤ 32*k := by omega
  refine ⟨k,n.trans_le nk,lo,hi,?_,?_⟩
  · apply le_trans _ le
    apply (Nat.pow_le_pow_iff_left (by decide : (6:ℕ) ≠ 0)).mp
    rw [stretch,←pow_mul,←pow_mul]
    exact ((h q (by omega)).trans (Nat.mul_le_mul_right q (Nat.le_succ C))).trans j
  · exact ((Nat.le_mul_of_pos_left q (Nat.succ_pos C)).trans j).trans
      (Nat.pow_le_pow_left le _)

#print axioms choose_spot

end
end ThreeCubesResearch.RN
