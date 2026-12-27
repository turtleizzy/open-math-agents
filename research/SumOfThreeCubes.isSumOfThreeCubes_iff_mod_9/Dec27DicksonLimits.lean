import Dec27DicksonSwap

/-! All four unscaled functions grow to degree six. -/

namespace ThreeCubesResearch.Dickson
open Filter Topology NormGrid

theorem lead_mid (n l : ℤ) :
    Lead 2 (fun i => mid n l i) (n^2*(L n l)^2) := by
  simpa [mid] using (((Lead.var.pow 2).scale (n^2*(L n l)^2)).sub
    (Lead.small (P n l) (by decide : 1*2 ≠ 0)))

theorem lead_top (n l : ℤ) :
    Lead 6 (fun i => top n l i) (n*(n^2*(L n l)^2)^2) := by
  have v := (Lead.var.pow 2).mul ((lead_mid n l).pow 2)
  simpa [top] using (v.sub (Lead.small (L n l) (by decide : 1*2+2*2≠0))).scale n

theorem lead_A (n l : ℤ) :
    Lead 6 (fun i => A n l i) ((n^2*(L n l)^2)^3) := by
  simpa [A,left,N] using ((lead_mid n l).pow 3).add
    (Lead.small (n^2*(-L n l)^3) (by decide : 2*3≠0))

theorem lead_B_aux (n l : ℤ) {t : ℕ → ℤ} (h₁ : Lead 2 t 0)
    (h₂ : Lead 2 (fun i => (t i)^2) 1) :
    Lead 6 (fun i => B n l (t i)) ((h n l)^3) := by
  have hR := (h₂.scale (h n l)).add (h₁.scale (u n l).r)
  have hS := h₁.scale (u n l).s
  have hT := (Lead.small 1 (by decide : 2≠0)).add (h₁.scale (u n l).t)
  have v := (((hR.pow 3).add ((hS.pow 3).scale n)).add
    ((hT.pow 3).scale (n^2))).sub (((hR.mul hS).mul hT).scale (3*n))
  simpa [B,side,N,mul_assoc] using v

theorem lead_B (n l : ℤ) :
    Lead 6 (fun i : ℕ => B n l i) ((h n l)^3) ∧
    Lead 6 (fun i : ℕ => B n l (-i)) ((h n l)^3) := by
  have v : Lead 2 (fun i => i) 0 := by
    simpa using Lead.var.mul (Lead.small 1 one_ne_zero)
  constructor
  · apply lead_B_aux _ _ v
    simpa using Lead.var.pow 2
  · apply lead_B_aux
    · simpa using v.scale (-1)
    · simpa using Lead.var.pow 2

variable {n l t₀ : ℤ}

theorem Chart.limits (c : Chart n l t₀) :
    Tendsto (fun i : ℕ => (↑(P n l):ℝ)*(↑(A n l i):ℝ)/(↑(top n l i):ℝ)) atTop
       (𝓝 ((n:ℝ)*P n l*(↑(L n l):ℝ)^2)) ∧
    Tendsto (fun i : ℕ => (↑(P n l):ℝ)*(↑(B n l i):ℝ)/(↑(top n l i):ℝ)) atTop
       (𝓝 ((n:ℝ)*P n l/(↑(L n l):ℝ))) ∧
    Tendsto (fun i : ℕ => (↑(P n l):ℝ)*(↑(B n l (-i)):ℝ)/(↑(top n l i):ℝ)) atTop
       (𝓝 ((n:ℝ)*P n l/(↑(L n l):ℝ))) := by
  have hn := c.ng
  have hL := c.bounds.2.1.ne'
  have hq : n*(n^2*(L n l)^2)^2 ≠ 0 := by positivity
  have rn : (n:ℝ)≠0 := by exact_mod_cast hn
  have rl : (↑(L n l):ℝ)≠0 := by exact_mod_cast hL
  have hv := fun {f : ℕ → ℤ} {a : ℤ} (h : Lead 6 f a) =>
    (h.scale (P n l)).ratio (lead_top n l) hq
  have ha := hv (lead_A n l)
  have hb := hv (lead_B n l).1
  have hc := hv (lead_B n l).2
  unfold h at hb hc
  push_cast at ha hb hc
  have ea : (↑(P n l):ℝ)*((n:ℝ)^2*(↑(L n l):ℝ)^2)^3 /
      (n*((n:ℝ)^2*(↑(L n l):ℝ)^2)^2) = (n:ℝ)*P n l*(↑(L n l):ℝ)^2 := by
    field_simp
  have eb : (↑(P n l):ℝ)*((n:ℝ)^2*(↑(L n l):ℝ))^3 /
      (n*((n:ℝ)^2*(↑(L n l):ℝ)^2)^2) = (n:ℝ)*P n l/(↑(L n l):ℝ) := by
    field_simp
  rw [ea] at ha
  rw [eb] at hb hc
  exact ⟨ha,hb,hc⟩

theorem Chart.growth (c : Chart n l t₀) (K : ℤ) :
    ∀ᶠ i : ℕ in atTop, ∀ S : ℤ, P n l * S = top n l i → K < |S| := by
  have hn := c.ng
  have hL := c.bounds.2.1.ne'
  have hq : n*(n^2*(L n l)^2)^2 ≠ 0 := by positivity
  have g := ((lead_top n l).pow 2).grows (by decide) (sq_pos_of_ne_zero hq)
  filter_upwards [g.eventually_gt_atTop (↑((P n l*K)^2):ℝ)] with i hi
  intro S eq
  have e : (P n l*K)^2 < (P n l*S)^2 := by rw [eq];exact_mod_cast hi
  rw [mul_pow,mul_pow] at e
  exact (le_abs_self K).trans_lt <| sq_lt_sq.mp <|
    lt_of_mul_lt_mul_left e (sq_nonneg _)

#print axioms Chart.limits
#print axioms Chart.growth
end ThreeCubesResearch.Dickson
