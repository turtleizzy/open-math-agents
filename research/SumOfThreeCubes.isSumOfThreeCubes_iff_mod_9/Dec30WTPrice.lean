import Dec30WTPairs

/-! A universal sequence which screens small multiplicative heights on every interval. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

theorem half (h : Labels U) (v : Set.InjOn Int.natAbs (↑U : Set ℤ)) :
    (∑ x ∈ U, price x) ≤ 1/2 := by
  obtain ⟨c,d⟩ := chosen
  have i : Set.InjOn c (↑U : Set ℤ) := by
    intro x hx y hy e
    apply v hx hy
    rw [(d x).1,(d y).1,e]
  have z : Cells (U.image c) := by
    intro x l
    obtain ⟨m,r,rfl⟩ := mem_image.mp l
    exact pair_pos (h _ r).ne (d m).1
  have q := pairs z
  rw [sum_image i] at q
  apply le_trans _ q
  exact sum_le_sum fun x _ => by simp [price,(d x).2]

theorem cost : Allow price 1 := by
  intro U y
  let A := U.filter (fun x => 0≤ x)
  let B := U.filter (fun x => ¬0≤ x)
  have i : (∑ x ∈ A, price x) ≤ 1/2 := by
    refine half (fun x h => y x (mem_filter.mp h).1) ?_
    intro x h z l e
    have := (mem_filter.mp h).2
    have := (mem_filter.mp l).2
    omega
  have j : (∑ x ∈ B, price x) ≤ 1/2 := by
    refine half (fun x h => y x (mem_filter.mp h).1) ?_
    intro x h z l e
    have := (mem_filter.mp h).2
    have := (mem_filter.mp l).2
    omega
  rw [←sum_filter_add_sum_filter_not U (fun x => 0≤ x)]
  exact (add_le_add i j).trans (by norm_num)

def Rapid (f : ℕ → ℕ) : Prop := Universal f ∧ Bound f price 1

theorem exists_rapid (H : ℕ) : ∃ f, f 0=H ∧ Rapid f :=
  quantitative price_pos cost (by norm_num) H

variable {f : ℕ → ℕ}

theorem Rapid.bound (a : Rapid f) (v : Noncube m) (h : Through f k t m) (u : Pair m r) :
    3^t ≤ 9*2^k*height r := by
  have q := a.2 k t m v h
  have z : 0<(height (size m):ℝ) := one_div_pos.mp (price_pos _ v)
  rw [price,mul_one,←mul_div_assoc,mul_one] at q
  have i := (div_le_iff₀ z).mp q
  apply le_trans _ (Nat.mul_le_mul_left (9*2^k) (mono_height (smallest u)))
  exact_mod_cast i

#print axioms exists_rapid
#print axioms Rapid.bound
end

end ThreeCubesResearch.WT
