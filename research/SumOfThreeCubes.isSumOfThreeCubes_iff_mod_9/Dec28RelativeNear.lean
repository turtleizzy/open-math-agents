import Dec28BalanceAll

/-! Turning a strict window between leading coefficients into inequalities in the family. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra Filter
open Dickson (Lead)

variable {k g C D n L : ℤ} {T : Eis} {Y d : ℕ → ℤ} {X : ℕ → Eis}

def Near (L x y : ℤ) := L*(x-y)<y ∧ L*(y-x)<y

theorem Near.bound {x y : ℤ} (h : Near L x y) : L*|x-y| <y := by
  rcases le_total y x with r|r
  · rw [abs_of_nonneg (sub_nonneg.mpr r)]
    exact h.1
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr r)]
  exact h.2

theorem Near.scale {a x y : ℤ} (h : Near L x y) (p : 0<a) :
    Near L (a*x) (a*y) := by
  unfold Near
  rw [←mul_sub,←mul_sub,mul_left_comm L a,mul_left_comm L a]
  exact ⟨mul_lt_mul_of_pos_left h.1 p,mul_lt_mul_of_pos_left h.2 p⟩

theorem Near.unscale {a x y : ℤ} (h : Near L (a*x) (a*y)) (p : 0<a) :
    Near L x y := by
  unfold Near at h
  rw [←mul_sub,←mul_sub,mul_left_comm L a,mul_left_comm L a] at h
  exact ⟨lt_of_mul_lt_mul_left h.1 p.le,lt_of_mul_lt_mul_left h.2 p.le⟩

theorem beyond {f : ℕ → ℤ} {j : ℕ} {a : ℤ}
    (h : Lead j f a) (hj : j≠0) (p : 0<a) (B : ℤ) :
    ∀ᶠ i : ℕ in atTop, B<f i := by
  filter_upwards [(h.grows hj p).eventually_gt_atTop (B:ℝ)] with i hi
  exact_mod_cast hi

theorem near_of_lead {f g : ℕ → ℤ} {j : ℕ} {a b : ℤ}
    (hf : Lead j f a) (hg : Lead j g b) (hj : j≠0) (h : Near L a b) :
    ∀ᶠ i : ℕ in atTop, Near L (f i) (g i) := by
  filter_upwards [beyond (hg.sub ((hf.sub hg).scale L)) hj (sub_pos.mpr h.1) 0,
    beyond (hg.sub ((hg.sub hf).scale L)) hj (sub_pos.mpr h.2) 0] with i hi hi'
  exact ⟨sub_pos.mp hi,sub_pos.mp hi'⟩

theorem Size.sum (h : Size k g C D T Y d X) :
    Lead 6 (fun i => k*((X i).re+(X i).im)) (g*(D^3*T.norm*(T.re+T.im))) := by
  have v := h.pair.1.add h.pair.2
  rw [←mul_assoc g]
  generalize g*(D^3*T.norm)=r at v ⊢
  simpa [mul_add,mul_assoc] using v

#print axioms near_of_lead
#print axioms Size.sum

end ThreeCubesResearch.CubicBalance
