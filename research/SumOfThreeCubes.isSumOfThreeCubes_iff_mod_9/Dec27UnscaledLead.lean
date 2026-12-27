import Dec27UnscaledSupply
import Dec27DicksonDirection

/-! Growth of the two nested sextic families. -/
namespace ThreeCubesResearch.Unscaled
open Filter Topology NormGrid
open Dickson (Lead)

variable {n m d q c l G t₀ a b e f v : ℤ}

def coeff (d q c l : ℤ) := q*(d*((q*L c l)^2)^2)

theorem lead_total (d q c l : ℤ) :
    Lead 6 (fun i => q*top d q c l i) (coeff d q c l) := by
  have M : Lead 2 (fun i => mid q c l i) ((q*L c l)^2) := by
    simpa [mid] using (((Lead.var.pow 2).scale ((q*L c l)^2)).sub
      (Lead.small (P c l) (by decide : 1*2 ≠ 0)))
  simpa [top,coeff] using (((((Lead.var.pow 2).scale d).mul (M.pow 2)).sub
    (Lead.small (L c l) (by decide : 1*2+2*2≠0))).scale q)

theorem lead_bin (n a b e w : ℤ) :
    Lead 6 (fun i => bin n (path a e w i) b) (w^3) := by
  have u : Lead 2 (fun i => i) 0 := by
    simpa using Lead.var.mul (Lead.small 1 one_ne_zero)
  have v : Lead 2 (fun i => path a e w i) w := by
    simpa [path] using (((Lead.small a (by decide : 2≠0)).add
      (u.scale e)).add ((Lead.var.pow 2).scale w))
  simpa [bin] using (v.pow 3).add (Lead.small (n*b^3) (by decide : 2*3≠0))

theorem lead_side (n q c l j v : ℤ) :
    Lead 6 (fun i => B n q c l (j*i+v)) ((h n q c l*j^2)^3) := by
  have h₁ : Lead 2 (fun i => j*i+v) 0 := by
    simpa using (Lead.linear j v).mul (Lead.small 1 one_ne_zero)
  have hR := (((Lead.linear j v).pow 2).scale (h n q c l)).add (h₁.scale (u n q l).r)
  have hS := h₁.scale (u n q l).s
  have hT := (Lead.small 1 (by decide : 2≠0)).add (h₁.scale (u n q l).t)
  have r := (((hR.pow 3).add ((hS.pow 3).scale n)).add
    ((hT.pow 3).scale (n^2))).sub (((hR.mul hS).mul hT).scale (3*n))
  simpa [B,side,N,mul_assoc] using r

theorem lead_other (n q c l j v : ℤ) :
    Lead 6 (fun i => B n q c l (-(j*i+v))) ((h n q c l*j^2)^3) := by
  simpa only [neg_mul,neg_sq,neg_add] using lead_side n q c l (-j) (-v)

theorem Chart.nonzero (H : Chart n m d q c l G t₀ a b e f) :
    coeff d q c l≠0 ∧ h n q c l≠0 := by
  have ndq := H.sc.eq ▸ H.hn
  have nd : d≠0 := left_ne_zero_of_mul ndq
  have nq : q≠0 := right_ne_zero_of_mul ndq
  have nk := mul_ne_zero nq H.nl
  exact ⟨mul_ne_zero nq (mul_ne_zero nd (pow_ne_zero _ (pow_ne_zero _ nk))),
    mul_ne_zero H.hn nk⟩

theorem large {f : ℕ → ℤ} {a : ℤ} (F : Lead 6 f a) (ha : a≠0) (K : ℤ) :
    ∀ᶠ i : ℕ in atTop, |K| < |f i| := by
  have g := (F.pow 2).grows (by decide) (sq_pos_of_ne_zero ha)
  filter_upwards [g.eventually_gt_atTop (↑(K^2):ℝ)] with i hi
  exact sq_lt_sq.mp (by exact_mod_cast hi)

theorem Chart.start (H : Chart n m d q c l G t₀ a b e f) (nm : m≠0) :
    ∃ v : ℤ, v ≡ t₀ [ZMOD G] ∧ avoid n m q c l G v ≠ 0 := by
  have h₁ : (h n q c l*1^2)^3≠0 := by simpa using pow_ne_zero 3 H.nonzero.2
  have ha := large (lead_side n q c l 1 0) h₁ 0
  have hb := large (lead_other n q c l 1 0) h₁ 0
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ha.and hb)
  obtain ⟨i,hi,ei⟩ := Dickson.high_mod G H.ng t₀ T
  obtain ⟨p,r⟩ := hT i hi
  simp only [abs_zero,one_mul,add_zero,abs_pos] at p r
  exact ⟨i,ei,mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero H.ng
    (mul_ne_zero (pow_ne_zero 2 H.hn) H.np)) (mul_ne_zero p nm)) (mul_ne_zero r nm))
    (mul_ne_zero H.hn H.nonzero.2)⟩

#print axioms Chart.start
end ThreeCubesResearch.Unscaled
