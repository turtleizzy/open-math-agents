import Dec30WTTrim

/-! A bounded total weight increases by a factor of at least three on any surviving label. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

def share (j : ℕ) := (1/2:ℝ)^j

theorem share_pos (j : ℕ) : 0< share j := by unfold share; positivity

theorem halve (j : ℕ) : share (j+1)=share j/2 := by unfold share; rw [pow_succ]; ring

structure Balance (W : ℤ → ℝ) (C : ℝ) (j : ℕ) where
  limit : ℕ
  cost : ℤ → ℝ
  lower : ∀ m, Noncube m → share j*W m ≤ cost m
  upper : Allow cost ((9-8*share j)*C)

def Next (a : Balance W C j) (b : Balance W C (j+1)) : Prop :=
  Strong a.limit b.limit ∧ ∀ m, Noncube m → Local b.limit m → 3*a.cost m ≤ b.cost m

theorem step (w : Pos W) (y : Allow W C) (c : 0< C) (a : Balance W C j) :
    ∃ b, Next a b := by
  have l := share_pos j
  have e : Pos a.cost := fun m h => (mul_pos l (w m h)).trans_le (a.lower _ h)
  obtain ⟨p,z,u⟩ := trim e a.upper (mul_pos l c) a.limit
  let F (m : ℤ) := 3*stays p a.cost m + share j * W m
  have b : Allow F ((9-8*share (j+1))*C) := by
    intro U v
    unfold F
    rw [sum_add_distrib,←mul_sum,←mul_sum,halve]
    linarith only [u _ v,mul_le_mul_of_nonneg_left (y U v) l.le]
  have i (m) (h : Noncube m) : share (j+1)*W m ≤ F m := by
    unfold F
    rw [halve]
    linarith only [(e.bounds h p).1,mul_pos l (w m h)]
  refine ⟨⟨p,F,i,b⟩,z,fun m h t => ?_⟩
  change 3*a.cost m ≤ F m
  simpa [F,stays,t] using (mul_pos l (w m h)).le

theorem path (w : Pos W) (y : Allow W C) (c : 0< C) (H : ℕ) :
    ∃ a : (j : ℕ) → Balance W C j, (a 0).limit=H ∧ ∀ j, Next (a j) (a (j+1)) := by
  choose d h using fun j (a : Balance W C j) => step w y c a
  let b : Balance W C 0 := ⟨H,W,fun m _ => by simp [share],by norm_num [share]; exact y⟩
  let a : (j : ℕ) → Balance W C j := Nat.rec (motive:=Balance W C) b d
  exact ⟨a,rfl,fun j => h j (a j)⟩

#print axioms path
end

end ThreeCubesResearch.WT
