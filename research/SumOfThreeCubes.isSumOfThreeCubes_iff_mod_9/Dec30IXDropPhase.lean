import Dec30IXDelay

/-! Two-component order comparison and the small remaining case. -/
namespace ThreeCubesResearch.IX.DropPhase

/-- In the central comparison F and G are the two component losses,
after subtracting the shift of order (−ω) from the reference line.
They have opposite monotonicities. The two implications use the
absent extreme indices at the respective test midpoints. -/
theorem select {F G F₀ G₀ δ x y : ℝ}
    (hf : F₀ ≤ F) (hg : G₀ ≤ G)
    (hu : F+G = min 0 δ) (hx : 0 < x) (hy : 0 < y)
    (hl : F₀ ≤ 0 → x < δ)
    (hr : G₀ ≤ 0 → y < δ) :
    0 < δ ∧ F+G=0 ∧ ((F ≤ 0 ∧ x < δ) ∨ (G ≤ 0 ∧ y < δ)) := by
  have h₁ : F+G ≤ 0 := hu.le.trans (min_le_left _ _)
  have h₂ : (F ≤ 0 ∧ x < δ) ∨ (G ≤ 0 ∧ y < δ) := by
    rcases le_or_gt F 0 with h|h
    · exact Or.inl ⟨h,hl (hf.trans h)⟩
    · exact Or.inr ⟨by linarith, hr (by linarith)⟩
  have hd : 0 < δ := by rcases h₂ with h|h <;> linarith
  exact ⟨hd, hu.trans (min_eq_left hd.le), h₂⟩

/-- The two affine upper bounds touching on an interval on which
the sum is zero are attained individually. -/
theorem touch {F G d : ℝ} (hf : F ≤ d) (hg : G ≤ -d) (h : F+G=0) :
    F=d ∧ G= -d := by constructor <;> linarith

theorem costs {Z C h q ω F G : ℝ}
    (hf : F=h-Z+ω) (hg : G=q-C-ω) (hc : F+G=0) :
    h+q=Z+C ∧ (F ≤ 0 → C+ω ≤ q) ∧ (G ≤ 0 → Z ≤ h+ω) := by
  exact ⟨by linarith, by intro; linarith, by intro; linarith⟩

theorem left_extra {C q q₀ p W ω : ℝ}
    (hq : C+ω ≤ q) (hw : 0 ≤ ω) (h : q+p*W ≤ q₀) :
    C+p*W ≤ q₀ := by linarith

theorem right_extra {Z h h₀ q V v ω s φ : ℝ}
    (hz : Z ≤ h+ω) (hq : ω ≤ q) (hw : 0 ≤ ω)
    (hφ : φ = Z+V-ω)
    (hh : h+(s+1)*(V-v)+v ≤ h₀) :
    φ+s*(V-v) ≤ h₀+q := by linarith

theorem first_height {l e s w y H c : ℝ}
    (he : 0 ≤ e) (hh : w+y ≤ H)
    (hc : 2*(s+1)*w-s*y ≤ c)
    (ha : 0 < (e+l+1/2)*w-c-e*H) :
    (e-s)*y < (l+1/2-2*(s+1))*w := by
  have h := mul_le_mul_of_nonneg_left hh he
  linarith

theorem last_height {m e s v t H d : ℝ}
    (he : 0 ≤ e) (hh : v+t ≤ H)
    (hd : 2*s*v-s*t ≤ d)
    (ha : 0 < (e+m+1/2)*v-d-e*H) :
    (e-s)*t < (m+1/2-2*s)*v := by
  have h := mul_le_mul_of_nonneg_left hh he
  linarith

/-- The first marked step after padding cannot have m≤4 in
the notation m=d−1−g. -/
theorem early {z d g p v k f d₀ s : ℤ}
    (hg : 11 ≤ g) (hp : 2 ≤ p)
    (hpg : g=p+v) (hm : d-1-g ≤ 4)
    (hv : z ≤ 2*v) (hv' : 3*v+1 ≤ g+z)
    (hk : z < 2*k) (hk' : 3*k ≤ f+z+1)
    (hd : 3*g = z+d-1) (hd₀ : 3*f = z+d₀-1)
    (hs : s ≤ 2)
    (hs₀ : s ≤ 0 → g < z-1 → z ≤ 9)
    (hs₂ : s=2 → f=k)
    (heq : s=1 → f=g → g<z-1 →
      (4*k-2*z-1)*(4*g-2*z+1)=(4*v-2*z+1)*(4*g-2*z+3)) :
    z=2*g-4 ∧ s=1 ∧ d<d₀ := by
  have h₁ : z=2*g-4 ∧ s=1 := by omega
  refine ⟨h₁.1,h₁.2,?_⟩
  by_contra! h
  have hfg : f=g := by omega
  exact ThreeCubesResearch.IX.Delay.no_tie (by omega) hv (heq h₁.2 hfg (by omega))

theorem degree {e m p s S T : ℤ}
    (he : 11 ≤ e) (hp : 2 ≤ p) (hm : 5 ≤ m) (hs : m+1 ≤ 3*p)
    (h : 3*e+3*p+1 ≤ S ∨ (3*e+2*s ≤ T ∧ p ≤ s ∧
      (e=11 → s=2 → m=5 → 37 < T))) :
    38 ≤ max S T := by rw [le_max_iff]; omega

#print axioms select
#print axioms touch
#print axioms costs
#print axioms left_extra
#print axioms right_extra
#print axioms first_height
#print axioms last_height
#print axioms early
#print axioms degree

end ThreeCubesResearch.IX.DropPhase
