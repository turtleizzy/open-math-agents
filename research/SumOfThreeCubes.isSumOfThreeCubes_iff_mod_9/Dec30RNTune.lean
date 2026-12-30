import Dec30RNSpot

/-! An arbitrarily small uniform failure rate on each modulus. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

def paid (A : Anchor m) (H U : ℕ) : Prop :=
  (H:ℝ)*total A*32^3 ≤ 4*U

theorem pay (A : Anchor m) (H : ℕ) : ∃ U : ℕ, 16 ≤ U ∧ paid A H U := by
  obtain ⟨U,h⟩ := exists_nat_gt ((H:ℝ)*total A*32^3)
  refine ⟨U+16,by omega,?_⟩
  unfold paid
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) U]

theorem sparse {H : ℕ} (v : paid A H U) (w : K.Plan) (hq : 0 < q)
    (ql : q ∣ L) (s : Spot U q k) :
    H * (events w L q (32*k)).card ≤ Fintype.card (K.Sample L) := by
  have c := union_cost w hq ql s.size
  have z : 4*(U:ℝ)*k^3 ≤ q := by exact_mod_cast s.lo
  let R : ℝ := Fintype.card (K.Sample L)
  have h : 0 ≤ R := Nat.cast_nonneg _
  have j := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg H)
  push_cast at j
  have low : (H:ℝ)*total A*32^3*k^3 ≤ q :=
    (mul_le_mul_of_nonneg_right v (by positivity)).trans z
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ) by positivity)
  unfold R at *
  linarith only [j,mul_le_mul_of_nonneg_left low h]

#print axioms sparse

end
end ThreeCubesResearch.RN
