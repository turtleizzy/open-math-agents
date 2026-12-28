import Dec28RelativeNear

/-! A sufficient pair of strict inequalities in the fixed parameters. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra Filter

variable {k g C D n L : ℤ} {T : Eis} {Y d : ℕ → ℤ} {X : ℕ → Eis}

structure Window (L C D : ℤ) (T : Eis) : Prop where
  pos : 0<C
  high : L*C^2<D^2*T.norm
  fit : Near L (D^3*T.norm*(T.re+T.im)) (C^3)

theorem Size.choose (h : Size k g C D T Y d X)
    (pk : 0<k) (pg : 0<g) (w : Window L C D T) (B : ℤ) :
    ∀ᶠ i : ℕ in atTop, B<d i ∧ L*d i<Y i ∧ L*|(X i).re+(X i).im-d i| <d i := by
  have pc := w.pos
  have e : 0<g*(D^2*T.norm*C)-L*(g*C^3) := by
    have u := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right w.high pc) pg
    linarith
  filter_upwards [beyond h.div (by decide) (by positivity) (k*B),
    beyond (h.base.sub (h.div.scale L)) (by decide) e 0,
    near_of_lead h.sum h.div (by decide) (w.fit.scale pg)] with i hi hj hr
  have hlt : L*(k*d i)<k*Y i := sub_pos.mp hj
  rw [mul_left_comm] at hlt
  exact ⟨lt_of_mul_lt_mul_left hi pk.le,lt_of_mul_lt_mul_left hlt pk.le,(hr.unscale pk).bound⟩

def Approximate (n L B : ℤ) := ∃ Y d X Z : ℤ, Y^3-n=d*(X^2-X*Z+Z^2) ∧
  B<d ∧ L*d<Y ∧ L*|X+Z-d| <d

theorem realize_window (h : Family n C D T) (w : Window L C D T) (B : ℤ) :
    Approximate n L B := by
  obtain ⟨k,g,pk,pg,Y,d,X,hz,h⟩ := h
  obtain ⟨i,hi⟩ := (hz.choose pk pg w B).exists
  exact ⟨Y i,d i,(X i).re,(X i).im,by rw [h,norm_formula],hi⟩

#print axioms realize_window

end ThreeCubesResearch.CubicBalance
