import Mathlib.Analysis.Polynomial.Basic

/-! Leading terms of sequences of integers and a short ratio interval. -/

namespace ThreeCubesResearch.Dickson
open Filter Topology

def Lead (k : ℕ) (f : ℕ → ℤ) (a : ℤ) : Prop :=
  Tendsto (fun i => (f i:ℝ)/(i:ℝ)^k) atTop (𝓝 (a:ℝ))

namespace Lead
variable {k j : ℕ} {f g : ℕ → ℤ} {a b : ℤ}

theorem const (c : ℤ) : Lead 0 (fun _ => c) c := by
  simp [Lead]

theorem small (c : ℤ) (hk : k ≠ 0) : Lead k (fun _ => c) 0 := by
  unfold Lead
  rw [Int.cast_zero]
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)

theorem var : Lead 1 (fun i => i) 1 := by
  unfold Lead
  rw [Int.cast_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp [hi.ne']

theorem add (hf : Lead k f a) (hg : Lead k g b) :
    Lead k (fun i => f i + g i) (a+b) := by
  unfold Lead at *
  simpa only [Int.cast_add,add_div] using hf.add hg

theorem sub (hf : Lead k f a) (hg : Lead k g b) :
    Lead k (fun i => f i - g i) (a-b) := by
  unfold Lead at *
  simpa only [Int.cast_sub,sub_div] using hf.sub hg

theorem mul (hf : Lead k f a) (hg : Lead j g b) :
    Lead (k+j) (fun i => f i * g i) (a*b) := by
  unfold Lead at *
  simpa only [Int.cast_mul,pow_add,mul_div_mul_comm] using hf.mul hg

theorem scale (c : ℤ) (hf : Lead k f a) :
    Lead k (fun i => c*f i) (c*a) := by simpa using (const c).mul hf

theorem pow (hf : Lead k f a) (d : ℕ) :
    Lead (k*d) (fun i => (f i)^d) (a^d) := by
  unfold Lead at *
  simpa only [Int.cast_pow,pow_mul,div_pow] using hf.pow d

theorem linear (d w : ℤ) : Lead 1 (fun i => d*i+w) d := by
  simpa using ((var.scale d).add (small w one_ne_zero))

theorem grows (hf : Lead k f a) (hk : k≠0) (ha : 0<a) :
    Tendsto (fun i => (f i : ℝ)) atTop atTop := by
  unfold Lead at hf
  have ht : Tendsto (fun i : ℕ => (i:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop
  refine (hf.pos_mul_atTop (by exact_mod_cast ha) ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp [hi.ne']

theorem ratio (hf : Lead k f a) (hg : Lead k g b) (hb : b≠0) :
    Tendsto (fun i => (f i:ℝ)/(g i:ℝ)) atTop (𝓝 ((a:ℝ)/b)) := by
  unfold Lead at *
  refine (hf.div hg (by exact_mod_cast hb)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact div_div_div_cancel_right₀ (pow_ne_zero k (by exact_mod_cast hi.ne' : (i:ℝ)≠0)) _ _

theorem window (hf : Lead k f a) (hg : Lead k (fun i => f (i+1)) a) (ha : 0<a) (hk : k≠0)
    {L U : ℝ} (hl : 0<L) (hu : L<U) :
    ∀ᶠ p : ℕ in atTop, ∃ i, L*p < (f i:ℝ) ∧ (f i:ℝ) < U*p := by
  classical
  have hast : 1 < U/L := (one_lt_div hl).mpr hu
  have lim := hg.ratio hf ha.ne'
  rw [div_self (by exact_mod_cast ha.ne' : (a:ℝ) ≠ 0)] at lim
  have growth := hf.grows hk ha
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    ((lim.eventually_lt_const hast).and (growth.eventually_gt_atTop 0))
  have st : Tendsto (fun p : ℕ => L*(p:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hl
  filter_upwards [st.eventually_gt_atTop (f j:ℝ)] with p hp
  have ex : ∃ i : ℕ, j ≤ i ∧ L*p < (f i:ℝ) :=
    ((eventually_ge_atTop j).and (growth.eventually_gt_atTop (L*p))).exists
  obtain ⟨h₁,h₂⟩ := Nat.find_spec ex
  have neq : Nat.find ex ≠ j := by intro e;rw [e] at h₂;exact (hp.trans h₂).false
  set i := Nat.find ex - 1
  have h₃ : j ≤ i := by unfold i;omega
  have e : i+1=Nat.find ex := by unfold i;omega
  have prev : (f i:ℝ) ≤ L*p := le_of_not_gt (fun he =>
    Nat.find_min ex (show i < Nat.find ex by omega) ⟨h₃,he⟩)
  obtain ⟨h,pos⟩ := hj i h₃
  rw [e] at h
  exact ⟨_,h₂,lt_of_mul_lt_mul_left (by
    have ineq := (div_lt_div_iff₀ pos hl).mp h
    nlinarith [mul_le_mul_of_nonneg_left prev (show 0 ≤ U by linarith)]) hl.le⟩

end Lead
#print axioms Lead.window
end ThreeCubesResearch.Dickson
