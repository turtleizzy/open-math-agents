import Dec30VTOrigin
import Dec30NXKappa

/-! The global cube-ratio test and arbitrary rescalings of the output by cubes. -/
noncomputable section
namespace ThreeCubesResearch.VT.Ban

open Filter Topology Bridge.Reflect NX.Toric Finset
open scoped Classical

set_option maxHeartbeats 2200000

variable {n a b c : ℤ}

def Lift (n a b c : ℤ) :=
  ∃ i j k d, Path a b c i j k ∧ Row n i j k d ∧ d≠0 ∧ Primitive i j k ∧ Trivial i j

theorem Lift.reach (h : Lift n a b c) : Reach n a b c := by
  obtain ⟨i,j,k,d,v,w,u,p,vv⟩ := h
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := w.ratio u p vv
  exact ⟨x,y,z,v,w.level⟩

def ByRatio (m : ℕ) :=
  ∃ a b c, Origin m a b c ∧ (Lift m a b c ∨ Lift (-(m:ℤ)) a b c)

theorem ratio_zero : Tendsto (freq ByRatio) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds origin_zero
    (freq_nonneg _) (freq_mono _)
  rintro m ⟨a,b,c,h,r⟩
  exact ⟨a,b,c,h,r.imp Lift.reach Lift.reach⟩

def MulAt (P : ℕ → Prop) (d n : ℕ) : Prop := ∃ m, P m ∧ n=d*m

variable {P : ℕ → Prop}

theorem mul_count (d N : ℕ) : (bin (MulAt P d) N).card ≤ (bin P (N/d)).card := by
  have u : bin (MulAt P d) N ⊆ (bin P (N/d)).image (d*·) := by
    intro n i
    obtain ⟨h,m,j,rfl⟩ := mem_filter.mp i
    obtain ⟨x,y⟩ := mem_Icc.mp h
    have l : 0<d := by by_contra! q;simp [Nat.eq_zero_of_le_zero q] at x
    have k : 0 < m := by by_contra! q;simp [Nat.eq_zero_of_le_zero q] at x
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨k,
      (Nat.le_div_iff_mul_le l).mpr (by rwa [mul_comm])⟩,j⟩,rfl⟩
  exact (card_le_card u).trans card_image_le

theorem mul_bound (P : ℕ → Prop) (d N : ℕ) : freq (MulAt P d) N ≤ (d:ℝ)⁻¹ := by
  have h : (bin (MulAt P d) N).card≤ N/d :=
    (mul_count d N).trans ((card_filter_le _ _).trans (by simp [Nat.card_Icc]))
  unfold freq
  rcases d.eq_zero_or_pos with rfl|p
  · simp at h
    simp [h]
  rcases N.eq_zero_or_pos with rfl|l
  · simp
  rw [div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self N _)

theorem mul_zero (h : Tendsto (freq P) atTop (𝓝 0)) (d : ℕ) :
    Tendsto (freq (MulAt P d)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (freq_nonneg _) ?_
  intro N
  have j : bin P (N/d) ⊆ bin P N := by
    intro n i
    obtain ⟨x,y⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp x).1,
      (mem_Icc.mp x).2.trans (Nat.div_le_self _ _)⟩,y⟩
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((mul_count d N).trans (card_le_card j))) (by positivity)

def Scale (P : ℕ → Prop) (k n : ℕ) := ∃ g, MulAt P (g^k) n

theorem scale_zero (h : Tendsto (freq P) atTop (𝓝 0)) {k : ℕ} (l : 2≤k) :
    Tendsto (freq (Scale P k)) atTop (𝓝 0) := by
  have y : -(k:ℝ)< -1 := by have : (2:ℝ)≤k := by exact_mod_cast l
                            linarith
  refine covers (Q:=fun g => MulAt P (g^k)) (Real.summable_nat_rpow.mpr y)
    ?_ (fun g => mul_zero h _) (fun _ i => i)
  intro g N
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,←Nat.cast_pow]
  exact mul_bound _ _ _

theorem cubed_ratio_zero : Tendsto (freq (Scale ByRatio 3)) atTop (𝓝 0) :=
  scale_zero ratio_zero (by decide)

theorem square_cube_zero : Tendsto (freq (Scale (Scale (fun n => Hit n) 2) 3)) atTop (𝓝 0) :=
  scale_zero (scale_zero origin_zero (by decide)) (by decide)

#print axioms Lift.reach
#print axioms ratio_zero
#print axioms cubed_ratio_zero
#print axioms square_cube_zero

end ThreeCubesResearch.VT.Ban
end
