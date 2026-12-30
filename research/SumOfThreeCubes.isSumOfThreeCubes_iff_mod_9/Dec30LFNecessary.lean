import Dec30LFResidue

/-! Every compatible row of critical height supplies a common finite phase constant for all divisors. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

open RootBarrier

theorem uniform (h : Slow 1 3 T) : ∃ M : ℤ, 0 < M ∧
    ∀ q : ℕ, 0 < q → sz (T q)^3 ≤ M*(q:ℤ)^4 := by
  obtain ⟨c,N,u⟩ := h
  let b := ∑ q ∈ Finset.range (N+1), sz (T q)^3
  have p : 0 ≤ b := sum_nonneg fun _ _ => pow_nonneg (sz_nonneg _) _
  refine ⟨b+|c| +1,by have := abs_nonneg c;omega,?_⟩
  intro q y
  by_cases z : N < q
  · exact (u q z).trans (mul_le_mul_of_nonneg_right
      (by have := le_abs_self c;omega) (by positivity))
  have t : sz (T q)^3 ≤ b := single_le_sum (f:=fun q => sz (T q)^3)
    (fun _ _ => pow_nonneg (sz_nonneg _) _) (mem_range.mpr (by omega))
  have l : (1:ℤ) ≤ q := by exact_mod_cast y
  have := abs_nonneg c
  exact (t.trans (by omega : b ≤ b+|c| +1)).trans
    (le_mul_of_one_le_right (by omega) (one_le_pow₀ l))

theorem search_of_critical (h : Critical n) : Search n := by
  obtain ⟨T,row,s⟩ := h
  obtain ⟨M,p,l⟩ := uniform s
  refine ⟨24^3*8*(M+1),by positivity,?_⟩
  intro L x
  have g : (L:ℤ) ∣ n-cube (T L) := by
    rw [←neg_sub]
    exact dvd_neg.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (row.precise L x))
  refine ⟨red L (T L),red_small x _,red_level g,?_⟩
  intro q d e
  have k := Nat.pos_of_dvd_of_pos d x
  rw [red_down d,red_eq (row.compatible q L k x d)]
  exact check_of_precise (row.precise _ k) (l _ k) e

#print axioms search_of_critical

end
end ThreeCubesResearch.LF
