import Dec27TriBox

/-! Each of the first two pair sums can be lifted at a cost at most 6|n|. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid

variable {x n w : ℤ} {A : Vec ℤ}

theorem Small.norm (h : Small n x A) (hn : n≠0) :
    |N n A| ≤ 6* |n| * |x| := by
  have hp : 0 < |n| := abs_pos.mpr hn
  have p : |A.r| * |A.s| * |A.t| ≤ |x| := by
    apply (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = |A.r|^3* |A.s|^3*(|A.t|^3* |n|) := by ring
      _ ≤ |x| * |n| * |x| * |x| := by
        gcongr
        · exact h.first
        · exact h.second
        · exact h.third
      _ = _ := by ring
  unfold N
  calc
    _ ≤ |A.r^3+n*A.s^3+n^2*A.t^3| + |3*n*A.r*A.s*A.t| := abs_sub _ _
    _ ≤ |A.r^3| + |n*A.s^3| + |n^2*A.t^3| + |3*n*A.r*A.s*A.t| :=
      add_le_add_left (abs_add_three ..) _
    _ = |A.r|^3 + |n| * |A.s|^3 + |n| * (|A.t|^3* |n|)+
        3* |n| * (|A.r| * |A.s| * |A.t|) := by
      simp only [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<3)]
      ring
    _ ≤ |x| * |n| + |n| * |x| + |n| * |x| + 3* |n| * |x| := by
      gcongr
      · exact h.first
      · exact h.second
      · exact h.third
    _ = _ := by ring

def Allowed (n k : ℤ) := 1 ≤ k ∧ k ≤ 6 * |n|

theorem short (hn : ReciprocalPlane.Noncube n) (hx : x≠0) (hw : x ∣ n-w^3) :
    ∃ (k : ℤ) (A : Vec ℤ), Allowed n k ∧ Small n x A ∧ x ∣ ev w A ∧ N n A=k*x := by
  have n0 : n≠0 := by simpa using hn 0
  obtain ⟨A,sm,dv,ne⟩ := reduce hx n0 w
  have nz : N n A ≠ 0 := by
    by_cases h : A.s≠0 ∨ A.t≠0
    · exact ReciprocalPlane.norm_ne hn h
    push Not at h
    have hr : A.r≠0 := ne.resolve_right (by simp [h.1,h.2])
    simp [N,h.1,h.2,hr]
  obtain ⟨k,hk⟩ := divides_norm hw dv
  have b := sm.norm n0
  rw [hk,abs_mul,_root_.mul_comm |x|] at b
  have le := le_of_mul_le_mul_right b (abs_pos.mpr hx)
  have nk : k≠0 := fun e => nz (by rw [hk,e,mul_zero])
  by_cases h : 0<k
  · exact ⟨k,A,⟨by omega,by rwa [abs_of_pos h] at le⟩,sm,dv,hk.trans (_root_.mul_comm ..)⟩
  refine ⟨-k,sc (-1) A,⟨by omega,by rwa [abs_of_neg (by omega : k<0)] at le⟩,?_,?_,?_⟩
  · exact ⟨by simpa [sc] using sm.first,by simpa [sc] using sm.second,
      by simpa [sc] using sm.third⟩
  · rw [show ev w (sc (-1) A) = -ev w A by simp only [ev,sc]; ring]
    exact dvd_neg.mpr dv
  · rw [norm_sc,hk]
    ring

#print axioms short
end ThreeCubesResearch.ThreeFactors
