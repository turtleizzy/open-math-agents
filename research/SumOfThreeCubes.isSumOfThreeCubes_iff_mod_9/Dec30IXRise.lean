import Dec30IXVanish

/-! Four changes of weight at a cancelling internal tie. -/
namespace ThreeCubesResearch.IX.Vanish

variable {e i s t u v D G x y z : ℝ}

/-- The two alternatives provided by a change of weight of size r. -/
def alternatives (G i s t u v x y z r : ℝ) : Prop :=
  (r*(G-t) ≤ x ∨ z-i*r-u*(r/(1-r)) ≤ x) ∧
  (r*(G-s) ≤ y ∨ z-v*(r/(1-r)) ≤ y)

theorem force_first {a b p q : ℝ}
    (h : D+x+y < z)
    (hx : a ≤ x ∨ z-p ≤ x) (hy : b ≤ y ∨ z-q ≤ y)
    (hp : p ≤ D+b) (hq : q ≤ D+a) (hpq : p+q ≤ D+z) :
    a ≤ x ∧ b ≤ y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  all_goals first | exact ⟨hx,hy⟩ | exfalso; linarith

structure Costs (e i s t u v D G : ℝ) : Prop where
  mult : 30 ≤ e
  slope : 1 ≤ i
  up : 0 ≤ u
  vp : 0 ≤ v
  uc : u < e/4+1-17*i/4
  vc : v < e/4+1/2-13*i/4
  first : G = 3*e+1-i
  overlap : G ≤ s+t
  tie : s+u-1 = t+v-i
  base : D = (s+t-u-v)/2-e-1-i/2

theorem endpoint_costs (h : Costs e i s t u v D G) :
    0 ≤ D ∧ i*(6/7)+6*u ≤ D+6/7*(G-s) ∧ 6*v ≤ D+6/7*(G-t) ∧
    2*(u+v)+2*i+2*e+2 ≤ G ∧ 6*(u+v) ≤ G := by
  rcases h with ⟨he,hi,hu,hv,huc,hvc,hg,ho,ht,hD⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem step {r w : ℝ} (h : Costs e i s t u v D G)
    (hc : D+x+y < z) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 6/7) (hstep : r/(1-r) ≤ 1+6*w)
    (hxy : w*(2*G-s-t) ≤ x+y)
    (ha : alternatives G i s t u v x y z r) :
    r*(2*G-s-t) ≤ x+y := by
  obtain ⟨hD,h1,h2,h3,h4⟩ := endpoint_costs h
  have hr1 : 0 < 1-r := by linarith
  have hk : r/(1-r) ≤ 7*r := (div_le_iff₀ hr1).mpr (by nlinarith)
  have hp : i*r+u*(r/(1-r)) ≤ D+r*(G-s) := by
    have hx := mul_le_mul_of_nonneg_left hk h.up
    nlinarith only [hx,mul_le_mul_of_nonneg_left h1 hr.le,mul_le_mul_of_nonneg_right hr' hD]
  have hq : v*(r/(1-r)) ≤ D+r*(G-t) := by
    have hy := mul_le_mul_of_nonneg_left hk h.vp
    nlinarith only [hy,mul_le_mul_of_nonneg_left h2 hr.le,mul_le_mul_of_nonneg_right hr' hD]
  have hpq : i*r+u*(r/(1-r))+v*(r/(1-r)) ≤ D+z := by
    have h0 := mul_le_mul_of_nonneg_left hstep (add_nonneg h.up h.vp)
    have h5 := mul_le_mul_of_nonneg_left h4 hw
    have h6 := mul_le_mul_of_nonneg_left h.overlap (sub_nonneg.mpr hw')
    have h7 := mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) (show 0 ≤ i by linarith [h.slope])
    linarith only [h0,h5,h6,h7,h3,hxy,hc,h.base]
  have hx : r*(G-t) ≤ x ∨ z-(i*r+u*(r/(1-r))) ≤ x :=
    ha.1.imp_right (fun h => by linarith only [h])
  have hy := ha.2
  obtain ⟨hx',hy'⟩ := force_first hc hx hy hp hq hpq
  linarith only [hx',hy']

theorem rise (h : Costs e i s t u v D G) (hc : D+x+y < z)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∀ r : ℝ, 0 < r → r < 1 → alternatives G i s t u v x y z r) :
    13/7*G ≤ s+t+x+y := by
  have h0 : 0*(2*G-s-t) ≤ x+y := by linarith
  have h1 := step (r:=1/2) h hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h0 (ha _ (by norm_num) (by norm_num))
  have h2 := step (r:=4/5) h hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h1 (ha _ (by norm_num) (by norm_num))
  have h3 := step (r:=5/6) h hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h2 (ha _ (by norm_num) (by norm_num))
  have h4 := step (r:=6/7) h hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h3 (ha _ (by norm_num) (by norm_num))
  linarith only [h4,h.overlap]

#print axioms force_first
#print axioms endpoint_costs
#print axioms step
#print axioms rise

end ThreeCubesResearch.IX.Vanish
