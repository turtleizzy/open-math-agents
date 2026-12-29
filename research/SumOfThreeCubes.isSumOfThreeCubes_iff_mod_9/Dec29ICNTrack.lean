import Dec29ICNSlice

/-! Logarithmic sizes along a sequence. A finite sum with a unique
largest exponent has the same size as that term. -/
namespace ThreeCubesResearch.ICN
open Filter Real

def Track (L f : ℕ → ℝ) (w : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in atTop, f i ≠ 0 ∧ |log (f i) - w * L i| ≤ C

namespace Track
variable {L f g : ℕ → ℝ} {w v c : ℝ}

theorem const (hc : c ≠ 0) (L : ℕ → ℝ) : Track L (fun _ => c) 0 :=
  ⟨|log c|,Eventually.of_forall fun i => ⟨hc,by simp⟩⟩

theorem congr (a : Track L f w) (h : f =ᶠ[atTop] g) : Track L g w := by
  obtain ⟨C,hC⟩ := a
  refine ⟨C,?_⟩
  filter_upwards [hC,h] with i hi he
  rwa [←he]

theorem nz (a : Track L f w) : ∀ᶠ i in atTop, f i ≠ 0 := by
  obtain ⟨_,h⟩ := a
  exact h.mono fun _ hi => hi.1

theorem mul (a : Track L f w) (b : Track L g v) :
    Track L (fun i => f i * g i) (w+v) := by
  obtain ⟨C,hC⟩ := a
  obtain ⟨D,hD⟩ := b
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  refine ⟨mul_ne_zero hi.1 hj.1,?_⟩
  rw [log_mul hi.1 hj.1,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hi.2 hj.2)

theorem div (a : Track L f w) (b : Track L g v) :
    Track L (fun i => f i / g i) (w-v) := by
  obtain ⟨C,hC⟩ := a
  obtain ⟨D,hD⟩ := b
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  refine ⟨div_ne_zero hi.1 hj.1,?_⟩
  rw [log_div hi.1 hj.1,sub_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hi.2 hj.2)

theorem zpow (a : Track L f w) (k : ℤ) :
    Track L (fun i => f i ^ k) (k*w) := by
  obtain ⟨C,hC⟩ := a
  refine ⟨|(k:ℝ)| * C,?_⟩
  filter_upwards [hC] with i hi
  refine ⟨zpow_ne_zero k hi.1,?_⟩
  rw [log_zpow,mul_assoc,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hi.2 (abs_nonneg _)

theorem pow (a : Track L f w) (k : ℕ) :
    Track L (fun i => f i ^ k) (k*w) := by
  simpa only [Int.cast_natCast,zpow_natCast] using a.zpow (k:ℤ)

theorem exceeds (a : Track L f w) (b : Track L g v)
    (hL : Tendsto L atTop atTop) (hw : v < w) :
    ∀ᶠ i in atTop, 2 * |g i| < |f i| := by
  obtain ⟨C,hC⟩ := a
  obtain ⟨D,hD⟩ := b
  filter_upwards [hC,hD,hL.eventually (eventually_gt_atTop ((C+D+1)/(w-v)))]
    with i hi hj h
  have p := (div_lt_iff₀ (sub_pos.mpr hw)).mp h
  have k : 0 < 2 * |g i| := mul_pos (by norm_num) (abs_pos.mpr hj.1)
  apply (log_lt_log_iff k (abs_pos.mpr hi.1)).mp
  rw [log_mul (by norm_num) (abs_pos.mpr hj.1).ne',log_abs,log_abs]
  linarith [(abs_sub_le_iff.mp hi.2).2,(abs_sub_le_iff.mp hj.2).1,log_two]

theorem add_of_lt (a : Track L f w) (b : Track L g v)
    (hL : Tendsto L atTop atTop) (hw : v < w) :
    Track L (fun i => f i + g i) w := by
  have h := a.exceeds b hL hw
  obtain ⟨C,hC⟩ := a
  refine ⟨C+1,?_⟩
  filter_upwards [h,hC] with i hi hj
  have k := abs_sub (f i + g i) (g i)
  rw [add_sub_cancel_right] at k
  have t : 0 < |f i + g i| := by linarith [abs_nonneg (g i)]
  have h₁ := log_le_log t
    (show |f i + g i| ≤ 2 * |f i| by linarith [abs_add_le (f i) (g i), abs_nonneg (g i)])
  have h₂ := log_le_log (abs_pos.mpr hj.1)
    (show |f i| ≤ 2 * |f i + g i| by linarith [abs_nonneg (g i)])
  rw [log_mul (by norm_num) (abs_pos.mpr hj.1).ne',log_abs,log_abs] at h₁
  rw [log_mul (by norm_num) t.ne',log_abs,log_abs] at h₂
  exact ⟨abs_pos.mp t,abs_sub_le_iff.mpr
    ⟨by linarith [(abs_sub_le_iff.mp hj.2).1,log_two],
     by linarith [(abs_sub_le_iff.mp hj.2).2,log_two]⟩⟩

theorem add_const (a : Track L f w) (hL : Tendsto L atTop atTop) (hw : 0 < w)
    (c : ℝ) : Track L (fun i => f i + c) w := by
  by_cases hc : c=0
  · simpa [hc] using a
  exact a.add_of_lt (const hc L) hL hw

theorem add_sum {α : Type*} {S : Finset α} {A : α → ℕ → ℝ} {W : α → ℝ}
    (a : Track L f w) (hL : Tendsto L atTop atTop)
    (b : ∀ j ∈ S, Track L (A j) (W j)) (h : ∀ j ∈ S, W j < w) :
    Track L (fun i => f i + ∑ j ∈ S, A j i) w := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using a
  | @insert j S hj ih =>
    have k := a.add_of_lt (b j (by simp)) hL (h j (by simp))
    have l := ih k (fun u hu => b u (by simp [hu])) (fun u hu => h u (by simp [hu]))
    simpa only [Finset.sum_insert hj,add_assoc] using l

theorem sum {α : Type*} {S : Finset α} {A : α → ℕ → ℝ} {W : α → ℝ} {k : α}
    (hL : Tendsto L atTop atTop) (hk : k ∈ S)
    (b : ∀ j ∈ S, Track L (A j) (W j)) (h : ∀ j ∈ S, j ≠ k → W j < W k) :
    Track L (fun i => ∑ j ∈ S, A j i) (W k) := by
  classical
  have a := (b k hk).add_sum (S:=S.erase k) (A:=A) (W:=W) hL
    (fun j hj => b j (Finset.mem_erase.mp hj).2)
    (fun j hj => h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  exact a.congr (Eventually.of_forall fun i =>
    Finset.add_sum_erase S (fun j => A j i) hk)

theorem le_of_dvd {x y : ℕ → ℤ}
    (a : Track L (fun i => x i) w) (b : Track L (fun i => y i) v)
    (hL : Tendsto L atTop atTop) (h : ∀ i, x i ∣ y i) : w ≤ v := by
  by_contra! hv
  obtain ⟨i,hi,hj⟩ := ((a.exceeds b hL hv).and b.nz).exists
  have q : y i ≠ 0 := by exact_mod_cast hj
  have t : |x i| ≤ |y i| := Int.le_of_dvd (abs_pos.mpr q) (by simpa using h i)
  have t' : |(x i:ℝ)| ≤ |(y i:ℝ)| := by exact_mod_cast t
  linarith [abs_nonneg (y i:ℝ)]

#print axioms sum
#print axioms le_of_dvd
end Track
end ThreeCubesResearch.ICN
