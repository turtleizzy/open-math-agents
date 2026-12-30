import Dec30IXRise

/-! Consequences of repeated changes of weight at a completely cancelling side tie. -/
namespace ThreeCubesResearch.IX.Vanish

variable {e l m i c d s t u v r b H z x y n D G : ℝ}

theorem outer_width {a b K cs ct X₁ X₂ : ℝ}
    (hab : a+b=3*e+1)
    (hk : i-a-1 ≤ K) (hk' : -b ≤ K)
    (hx : x+s = min cs (3*e+2-i+v)) (hy : y+t = min ct (3*e+u))
    (h1 : X₁ ≤ max (a+1+z-cs) (max (-b-v+z+i) (-cs-K+z+i)))
    (h2 : min (a+u-z-i-1) (min (-b+ct-z-i) (K+ct-z-i)) ≤ X₂)
    (hn : n ≤ X₁-X₂) :
    n ≤ 2*z+3*e+2+i-(s+t+x+y) := by
  have hu : X₁ ≤ a+1+z-(x+s) := by
    rw [hx]
    apply h1.trans
    simp only [max_le_iff]
    have h3 := min_le_left cs (3*e+2-i+v)
    have h4 := min_le_right cs (3*e+2-i+v)
    exact ⟨by linarith,by linarith,by linarith⟩
  have hl : -b+(y+t)-z-i ≤ X₂ := by
    rw [hy]
    apply LE.le.trans _ h2
    simp only [le_min_iff]
    have h3 := min_le_left ct (3*e+u)
    have h4 := min_le_right ct (3*e+u)
    exact ⟨by linarith,by linarith,by linarith⟩
  linarith only [hab,hu,hl,hn]

/-- The two root counts give the price of cancellation. -/
theorem cost_from_counts (h : Side e l m i c d s t u v r b H)
    (hov : 3*e+1-i ≤ s+t)
    (hn : 2*e+1/2+z < n) (hw : n ≤ 2*z+3*e+2+i-(s+t+x+y))
    (hg : G = 3*e+1-i) (hd : D = (s+t-u-v)/2-e-1-i/2) :
    Costs e i s t u v D G ∧ D+x+y < z-H := by
  obtain ⟨_,hu,hv⟩ := cancellation_caps h hov
  exact ⟨⟨h.mult,h.slope,h.up,h.vp,by linarith only [hu,h.right],
    by linarith only [hv,h.right],hg,by linarith only [hg,hov],
    h.heq.symm.trans h.heq',hd⟩,by linarith only [h.heq,h.heq',hd,hn,hw]⟩

/-- When a shifted outer product is the unique minimum, track an active
coefficient back to the original weight. -/
theorem intercept {r gs p' u' s' : ℝ}
    (hr' : r < 1)
    (hp : p' ≤ i*(1+r)) (hu : (1-r)*u' ≤ u) (hs : s' ≤ gs)
    (h0 : z+i ≤ p'+s'+u'-1) (heq : H = s+u-1) :
    (z-H)-i*r-u*(r/(1-r)) ≤ gs-s := by
  have h : 0 < 1-r := by linarith
  have h1 : u' ≤ u/(1-r) := (le_div_iff₀ h).mpr (by linarith only [hu])
  have h2 : u/(1-r) = u + u*(r/(1-r)) := by field_simp; ring
  linarith only [hp,hs,h0,heq,h1,h2]

theorem other_intercept {r gt v' t' : ℝ}
    (hr' : r < 1)
    (hv : (1-r)*v' ≤ v) (ht : t' ≤ gt)
    (h0 : z+i ≤ t'+v') (heq : H = t+v-i) :
    (z-H)-v*(r/(1-r)) ≤ gt-t := by
  have h : 0 < 1-r := by linarith
  have h1 : v' ≤ v/(1-r) := (le_div_iff₀ h).mpr (by linarith only [hv])
  have h2 : v/(1-r) = v + v*(r/(1-r)) := by field_simp; ring
  linarith only [ht,h0,heq,h1,h2]

theorem capped_rise {r r₀ cs ct : ℝ} (hr' : r < 1)
    (h : Side e l m i c d s t u v r₀ b H)
    (hg : G = 3*e+1-i)
    (hs : s ≤ cs) (ht : t ≤ ct)
    (hx : x+s = min cs (3*e+2-i+v)) (hy : y+t = min ct (3*e+u))
    (h1 : r*(G-t) ≤ cs-s ∨ z-H-i*r-u*(r/(1-r)) ≤ cs-s)
    (h2 : r*(G-s) ≤ ct-t ∨ z-H-v*(r/(1-r)) ≤ ct-t) :
    0 ≤ x ∧ 0 ≤ y ∧ alternatives G i s t u v x y (z-H) r := by
  obtain ⟨hs',ht',_⟩ := coarse_ranges h
  have hs0 : s ≤ 3*e+2-i+v := by linarith only [hs',h.vp]
  have ht0 : t ≤ 3*e+u := by linarith only [ht',h.up,h.slope]
  have h3 : s + r*(G-t) ≤ 3*e+2-i+v := by
    have h' := mul_le_mul_of_nonneg_right hr'.le (show 0 ≤ G-t by linarith only [ht',hg])
    linarith only [h',hg,h.heq,h.heq',h.slope,h.up]
  have h4 : t + r*(G-s) ≤ 3*e+u := by
    have h' := mul_le_mul_of_nonneg_right hr'.le (show 0 ≤ G-s by linarith only [hs',hg])
    linarith only [h',hg,h.heq,h.heq',h.vp]
  have hx0 : 0 ≤ x := by linarith only [hx,le_min hs hs0]
  have hy0 : 0 ≤ y := by linarith only [hy,le_min ht ht0]
  refine ⟨hx0,hy0,?_,?_⟩
  · rcases le_total cs (3*e+2-i+v) with hall|hall
    · rw [min_eq_left hall] at hx
      rwa [← show cs-s=x by linarith only [hx]]
    rw [min_eq_right hall] at hx
    exact Or.inl (by linarith only [h3,hx])
  · rcases le_total ct (3*e+u) with hall|hall
    · rw [min_eq_left hall] at hy
      rwa [← show ct-t=y by linarith only [hy]]
    rw [min_eq_right hall] at hy
    exact Or.inl (by linarith only [h4,hy])

theorem degree_sum {total : ℝ}
    (h : Side e l m i c d s t u v r b H)
    (hov : 3*e+1-i ≤ s+t) (hn : 2*e+1/2+z < n)
    (hw : n ≤ 2*z+3*e+2+i-(s+t+x+y))
    (hdeg : n ≤ total-3*e-1)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∀ f : ℝ, 0 < f → f < 1 →
      alternatives (3*e+1-i) i s t u v x y (z-H) f) :
    67*e+13-20*i < 7*total ∧ 47*e+5 < 5*total := by
  obtain ⟨hC,hΔ⟩ := cost_from_counts h hov hn hw rfl rfl
  have h1 := rise hC hΔ hx hy ha
  have h2 : 67*e+13-20*i < 7*total := by linarith only [h1,hw,hn,hdeg]
  exact ⟨h2,by linarith only [hC.uc,hC.up,hC.mult,h2]⟩

#print axioms outer_width
#print axioms cost_from_counts
#print axioms intercept
#print axioms other_intercept
#print axioms capped_rise
#print axioms degree_sum

end ThreeCubesResearch.IX.Vanish
