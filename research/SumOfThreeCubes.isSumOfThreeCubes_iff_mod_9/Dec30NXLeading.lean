import Dec27DicksonLead

/-! Leading coefficients in the reals for progressions with nonmonic denominators. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

open Filter Topology

def Leading (k : ℕ) (f : ℕ → ℤ) (a : ℝ) : Prop :=
  Tendsto (fun i => (f i:ℝ)/(i:ℝ)^k) atTop (𝓝 a)

namespace Leading

variable {k j : ℕ} {f g h : ℕ → ℤ} {a b : ℝ}

theorem linear (d w : ℤ) : Leading 1 (fun i => d*i+w) d :=
  Dickson.Lead.linear d w

theorem small (d : ℤ) (hk : k≠0) : Leading k (fun _ => d) 0 := by
  simpa only [Leading,Dickson.Lead,Int.cast_zero] using Dickson.Lead.small d hk

theorem const (d : ℤ) : Leading 0 (fun _ => d) d :=
  Dickson.Lead.const _

theorem add (hf : Leading k f a) (hg : Leading k g b) :
    Leading k (fun i => f i+g i) (a+b) := by
  unfold Leading at *
  simpa only [Int.cast_add,add_div] using hf.add hg

theorem sub (hf : Leading k f a) (hg : Leading k g b) :
    Leading k (fun i => f i-g i) (a-b) := by
  unfold Leading at *
  simpa only [Int.cast_sub,sub_div] using hf.sub hg

theorem mul (hf : Leading k f a) (hg : Leading j g b) :
    Leading (k+j) (fun i => f i*g i) (a*b) := by
  unfold Leading at *
  simpa only [Int.cast_mul,pow_add,mul_div_mul_comm] using hf.mul hg

theorem scale (c : ℤ) (hf : Leading k f a) :
    Leading k (fun i => c*f i) (c*a) := by simpa only [Nat.zero_add] using (const c).mul hf

theorem pow (hf : Leading k f a) (d : ℕ) :
    Leading (k*d) (fun i => (f i)^d) (a^d) := by
  unfold Leading at *
  simpa only [Int.cast_pow,pow_mul,div_pow] using hf.pow d

theorem pad (hf : Leading k f a) (l : k<j) :
    Leading j f 0 := by
  have v := hf.mul (small 1 (by omega : j-k ≠ 0))
  simpa only [Nat.add_sub_of_le (show k≤j by omega),mul_one,mul_zero] using v

theorem divide (hf : Leading (k+j) f a) (hg : Leading k g b) (hb : 0<b)
    (e : ∀ i, g i*h i=f i) : Leading j h (a/b) := by
  unfold Leading at *
  refine (hf.div hg hb.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0, hg.eventually_const_lt hb] with i hi gi
  have m : (i:ℝ) ≠ 0 := by positivity
  have p : (g i:ℝ) ≠ 0 := by
    intro z
    rw [z,zero_div] at gi
    exact (lt_irrefl 0) gi
  simp only [Pi.div_apply,←e,Int.cast_mul,pow_add]
  field_simp

theorem over (hf : Leading k f a) {d : ℤ} (hd : 0<d)
    (e : ∀ i, d*h i=f i) : Leading k h (a/d) := by
  have hi : Leading (0+k) f a := by simpa
  exact hi.divide (const d) (by positivity) e

theorem grows (hf : Leading k f a) (hk : k≠0) (ha : 0<a) (Z : ℤ) :
    ∀ᶠ i in atTop, Z < f i := by
  unfold Leading at hf
  have ht : Tendsto (fun i : ℕ => (i:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun i => (f i:ℝ)) atTop atTop := by
    refine (hf.pos_mul_atTop ha ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    simp [hi.ne']
  filter_upwards [h.eventually_gt_atTop Z] with i hi
  exact_mod_cast hi

#print axioms divide
#print axioms grows
end Leading

end ThreeCubesResearch.NX
