import Dec30NXLeading

/-! Two-sided integer power comparisons deduced from positive leading coefficients. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

open Filter

def Compared (C x y : ℤ) := x ≤ C*y ∧ y ≤ C*x

namespace Leading
variable {k j : ℕ} {f g : ℕ → ℤ} {a b : ℝ}

theorem less (hf : Leading k f a) (hg : Leading k g b) (hk : k≠0) (lt : a<b) :
    ∀ᶠ i in atTop, f i < g i := by
  filter_upwards [(hg.sub hf).grows hk (sub_pos.mpr lt) 0] with i hi
  exact sub_pos.mp hi

theorem below (hf : Leading k f a) (hg : Leading j g b)
    (hk : k≠0) (hj : j≠0) (hb : 0<b) :
    ∃ R : ℤ, 0<R ∧ ∀ C : ℤ, R≤C → ∀ᶠ i in atTop, (f i)^j ≤ C*(g i)^k := by
  obtain ⟨w,hw⟩ := exists_nat_gt (a^j/b^k)
  refine ⟨(w:ℤ)+1,by omega,fun C h => ?_⟩
  have e : Leading (k*j) (fun i => C*(g i)^k) (C*b^k) := by
    rw [Nat.mul_comm k]
    exact (hg.pow k).scale C
  have lt : a^j<C*b^k := by
    apply (div_lt_iff₀ (pow_pos hb k)).mp
    exact hw.trans (by exact_mod_cast (show (w:ℤ)<C by omega))
  filter_upwards [(hf.pow j).less e (Nat.mul_ne_zero hk hj) lt] with i hi
  exact hi.le

theorem compare (hf : Leading k f a) (hg : Leading j g b)
    (hk : k≠0) (hj : j≠0) (ha : 0<a) (hb : 0<b) :
    ∃ R : ℤ, 0<R ∧ ∀ C : ℤ, R≤C → ∀ᶠ i in atTop,
      Compared C ((f i)^j) ((g i)^k) := by
  obtain ⟨r,hr,er⟩ := hf.below hg hk hj hb
  obtain ⟨s,_,es⟩ := hg.below hf hj hk ha
  exact ⟨max r s,by omega,fun C h => (er C (by omega)).and (es C (by omega))⟩

#print axioms compare
end Leading

end ThreeCubesResearch.NX
