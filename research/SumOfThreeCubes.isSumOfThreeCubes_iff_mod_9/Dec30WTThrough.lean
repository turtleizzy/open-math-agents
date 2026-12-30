import Dec30WTBalance

/-! An exponential bound on every surviving noncube in every interval of one infinite sequence. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {f : ℕ → ℕ}

def Through (f : ℕ → ℕ) (k t : ℕ) (m : ℤ) :=
  ∀ i : ℕ, i< t → Local (f (k+i+1)) m

def Bound (f : ℕ → ℕ) (W : ℤ → ℝ) (C : ℝ) :=
  ∀ (k t : ℕ) (m : ℤ), Noncube m → Through f k t m → (3:ℝ)^t*W m ≤ 9*C*2^k

theorem control {a : (j : ℕ) → Balance W C j}
    (c : 0< C) (l : ∀ j, Next (a j) (a (j+1))) :
    Bound (fun j => (a j).limit) W C := by
  intro k t m v r
  have z : (3:ℝ)^t * (share k * W m) ≤ (a (k+t)).cost m := by
    induction t with
    | zero => simpa using (a k).lower m v
    | succ t ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih fun i e => r i (by omega)) (by norm_num)).trans
        ((l (k+t)).2 _ v (r t (by omega)))
  have h : (a (k+t)).cost m ≤ (9-8*share (k+t))*C := by
    simpa using (a (k+t)).upper {m} (by simp [Labels,v])
  have d : (3:ℝ)^t * (share k * W m) ≤ 9*C := by
    linarith only [z,h,mul_pos (share_pos (k+t)) c]
  rw [share,div_pow,one_pow] at d
  field_simp at d
  linarith only [d]

theorem tests (w : Pos W) (h : Bound f W C) (v : Noncube m) (k : ℕ) :
    ∃ j, k≤ j ∧ ∀ y : ZMod (f (j+1)), y^3≠m := by
  by_contra r
  have u (t : ℕ) : Through f k t m := by
    intro i _
    by_contra a
    exact r ⟨k+i,by omega,fun y e => a ⟨y,e⟩⟩
  obtain ⟨t,z⟩ := pow_unbounded_of_one_lt (9*C*2^k/W m) (by norm_num : (1:ℝ)<3)
  exact (not_lt_of_ge (h k t m v (u t))) ((div_lt_iff₀ (w _ v)).mp z)

theorem quantitative (w : Pos W) (y : Allow W C) (c : 0< C) (H : ℕ) :
    ∃ f, f 0=H ∧ Universal f ∧ Bound f W C := by
  obtain ⟨a,m,l⟩ := path w y c H
  have h := control c l
  exact ⟨fun j => (a j).limit,m,⟨strictMono_nat_of_lt_succ fun j => (l j).1.2.1,
    fun j => (l j).1,fun _ v => tests w h v⟩,h⟩

#print axioms quantitative
end

end ThreeCubesResearch.WT
