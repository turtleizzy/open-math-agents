import Dec28SABounds

/-! Elementary limit tools for moving coefficients and integer spacing. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

variable {ι : Type*} {l : Filter ι} {f g y a b : ι → ℝ} {A B D E : ℝ}

def Bdd (l : Filter ι) (f : ι → ℝ) := ∃ C : ℝ, ∀ᶠ i in l, |f i| ≤ C

theorem Bdd.of_limit (h : Tendsto f l (𝓝 A)) : Bdd l f :=
  ⟨|A|+1,(h.abs.eventually_lt_const (by linarith : |A| < |A|+1)).mono (fun _ hi => hi.le)⟩

theorem Bdd.mul (hf : Bdd l f) (hg : Bdd l g) : Bdd l (fun i => f i*g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a*b,?_⟩
  filter_upwards [ha,hb] with i hi hj
  rw [abs_mul]
  exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)

theorem Bdd.pow (hf : Bdd l f) (n : ℕ) : Bdd l (fun i => f i ^ n) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a^n,?_⟩
  filter_upwards [ha] with i hi
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi _

theorem Bdd.zero_mul (hg : Bdd l g) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => f i*g i) l (𝓝 0) := by
  apply hf.zero_mul_isBoundedUnder_le
  obtain ⟨a,ha⟩ := hg
  refine ⟨a,eventually_map.mpr ?_⟩
  simpa [Function.comp_def,Real.norm_eq_abs] using ha

theorem Grid.eventually_zero (hb : 0 < B) (hg : ∀ i, Grid B (f i))
    (hf : Tendsto f l (𝓝 0)) : ∀ᶠ i in l, f i = 0 := by
  have h : Tendsto (fun i => B*|f i|) l (𝓝 0) := by
    simpa using hf.abs.const_mul B
  filter_upwards [h.eventually_lt_const zero_lt_one] with i hi
  exact by_contra fun hn => hi.not_ge ((hg i).lower hb hn)

theorem integer_limit [l.NeBot] (hf : Tendsto f l (𝓝 A)) (hg : ∀ i, Grid 1 (f i)) :
    ∃ m : ℤ, A = (m:ℝ) := by
  have h : A ∈ Set.range (Int.cast : ℤ → ℝ) := by
    apply Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hf
    exact Eventually.of_forall fun i => by
      obtain ⟨m,hm⟩ := hg i
      exact ⟨m,by simpa using hm.symm⟩
  obtain ⟨m,hm⟩ := h
  exact ⟨m,hm.symm⟩

/-- Limit and first variation relative to a moving reference function. -/
structure Jet (l : Filter ι) (y f a : ι → ℝ) (A D : ℝ) : Prop where
  value : Tendsto f l (𝓝 A)
  base : Tendsto a l (𝓝 A)
  diff : Tendsto (fun i => (f i-a i)/y i) l (𝓝 D)

theorem Jet.same (h : Tendsto f l (𝓝 A)) : Jet l y f f A 0 :=
  ⟨h,h,by simp only [sub_self,zero_div]; exact tendsto_const_nhds⟩

theorem Jet.mul (hf : Jet l y f a A D) (hg : Jet l y g b B E) :
    Jet l y (fun i => f i*g i) (fun i => a i*b i) (A*B) (D*B+A*E) := by
  refine ⟨hf.value.mul hg.value,hf.base.mul hg.base,?_⟩
  refine ((hf.diff.mul hg.value).add (hf.base.mul hg.diff)).congr' ?_
  exact Eventually.of_forall fun i => by ring

theorem Jet.div (hf : Jet l y f a A D) (hg : Jet l y g b B E) (hb : B ≠ 0) :
    Jet l y (fun i => f i/g i) (fun i => a i/b i) (A/B) ((D*B-A*E)/B^2) := by
  refine ⟨hf.value.div hg.value hb,hf.base.div hg.base hb,?_⟩
  rw [sq]
  refine (((hf.diff.mul hg.base).sub (hf.base.mul hg.diff)).div
    (hg.value.mul hg.base) (mul_ne_zero hb hb)).congr' ?_
  filter_upwards [hg.value.eventually_ne hb,hg.base.eventually_ne hb] with i h g
  simp only [Pi.div_apply]
  field_simp [h,g]
  ring

theorem Jet.sq (hf : Jet l y f a A D) :
    Jet l y (fun i => f i ^ 2) (fun i => a i ^ 2) (A^2) (2*A*D) := by
  have h := hf.mul hf
  rw [show D*A + A*D = 2*A*D by ring] at h
  simpa only [pow_two] using h

#print axioms Bdd.zero_mul
#print axioms Grid.eventually_zero
#print axioms integer_limit
#print axioms Jet.mul
#print axioms Jet.div
#print axioms Jet.sq

end ThreeCubesResearch.CubicBalance.SkewAlgebra
