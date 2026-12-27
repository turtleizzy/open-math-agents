import Dec27MarkedSigns
import Dec27CRSeed

/-! Lift a finite seed to an integer factorization with a free choice of sign. -/
namespace ThreeCubesResearch.MarkedShift

open GUCone.Approx Dickson Filter CubicReturn.Line
variable {n m g b d l : ℤ}

def Seed (n m g b l d : ℤ) : Prop :=
  n = b^3+g*l ∧ l^2 ≡ 4*g+9*d^2*b^2 [ZMOD m]

theorem seed_of_root {g₀ t c a : ℤ} (hg : IsCoprime m g₀)
    (hn : n ≡ t^3+g₀*c [ZMOD m]) (ha : c^2 ≡ 4*g₀+9*a^2*t^2 [ZMOD m])
    (r : Root n g) (e : g ≡ g₀ [ZMOD m]) :
    ∃ b l : ℤ, b ≡ t [ZMOD m] ∧ ∀ d : ℤ, d ≡ a [ZMOD m] → Seed n m g b l d := by
  obtain ⟨u,hu⟩ := r
  have h := coprime_mod e hg
  obtain ⟨b,bt,bu⟩ := crt h t u
  obtain ⟨l,hl⟩ := ((bu.pow 3).trans hu).dvd
  have ht : b^3+g*c ≡ n [ZMOD m] := ((bt.pow 3).add (e.mul_right c)).trans hn.symm
  have hc : c ≡ l [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    apply h.dvd_of_dvd_mul_left
    rwa [show g*(l-c) = n-(b^3+g*c) by linear_combination -hl,← Int.modEq_iff_dvd]
  refine ⟨b,l,bt,fun d hd => ⟨by omega,(hc.symm.pow 2).trans (ha.trans ?_)⟩⟩
  exact ((e.mul_left 4).add (((hd.pow 2).mul_left 9).mul (bt.pow 2))).symm

private theorem choose_d (hm : 0 < m) (hg : 0 < g) (a b : ℤ) (s : Bool) :
    ∃ d : ℤ, d ≡ a [ZMOD m] ∧ (if s then 0 < b^2+3*g*d else b^2+3*g*d < 0) := by
  cases s
  · obtain ⟨z,hz,he⟩ := raise hm (-a) (b^2+1)
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ g by omega)
      (show 0 ≤ z by nlinarith [sq_nonneg b])
    exact ⟨-z,by simpa using he.neg,by simp only [Bool.false_eq_true, ↓reduceIte];linarith [sq_nonneg b]⟩
  obtain ⟨z,hz,he⟩ := raise hm a 1
  exact ⟨z,he,by simp only [↓reduceIte];nlinarith [mul_pos hg (show 0 < z by omega)]⟩

theorem seeds (hm : 0 < m) (m3 : 3∣m) (hc : Can n m) (s : Bool)
    {L U : ℝ} (hl : 0 < L) (hu : L < U) :
    ∀ᶠ p : ℕ in atTop, ∃ g b l d : ℤ,
      L*p < (g:ℝ) ∧ (g:ℝ) < U*p ∧ IsCoprime m g ∧ Seed n m g b l d ∧
      (∃ w : ℤ, w*Der g b l d ≡ smoothBound [ZMOD m]) ∧
      (if s then 0 < b^2+3*g*d else b^2+3*g*d < 0) := by
  obtain ⟨g₀,t,c,a,hg,hn,ha,i,hi⟩ := loc_all hm hc
  filter_upwards [window_one n hm.ne' m3 hg hl hu] with p hp
  obtain ⟨g,gp,pg,r,e⟩ := hp
  have pos : 0 < g := by
    have h : 0 < (g:ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ L*p) gp
    exact_mod_cast h
  obtain ⟨b,l,bt,h⟩ := seed_of_root hg hn ha r e
  obtain ⟨v,w,hv,hw⟩ := signs hm g b l a
  obtain ⟨d,hd,hs⟩ := choose_d hm pos v b s
  have h0 := h a (Int.ModEq.refl _)
  have hsq := (hd.pow 2).trans hv
  have he := h0.2.trans (((hsq.symm.mul_left 9).mul_right (b^2)).add_left (4*g))
  have hdw := ((der_congr (g:=g) (b:=b) (l:=l) hd).mul_left w).trans
    (hw.trans (der_congr hd.neg).symm)
  exact ⟨g,b,l,d,gp,pg,coprime_mod e hg,⟨h0.1,he⟩,
    derivative_bound (coprime_mod e hg) ⟨i,(bt.mul_left i).trans hi⟩ he hdw,hs⟩

#print axioms seeds
end ThreeCubesResearch.MarkedShift
