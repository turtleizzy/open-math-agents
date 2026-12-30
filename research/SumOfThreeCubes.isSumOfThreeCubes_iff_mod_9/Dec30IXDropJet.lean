import Mathlib

/-! Two extreme coefficient estimates and the rational contact bounds. -/
namespace ThreeCubesResearch.IX.DropJet

/-- The deficit in the right estimate pays for the possible
remaining interval on the left. -/
theorem second {m s e K v ζ r : ℝ}
    (hi : (m+1/2+s)*v+s*ζ+r < (K+1+s+1)*v)
    (hK : K=39-3*e)
    (he : e=11)  :
    r+s*ζ < (15/2-m)*v := by
  subst K e
  linarith

theorem large {m s v w D r θ ζ : ℝ}
    (hw : 0<w) (hv : 0<v) (hd : 0 ≤ D)
    (hm : 6 ≤ m) (hs : 3 ≤ s) (ht : θ+ζ=2*D)
    (hl : s*(w+θ) ≤ r)
    (hr : r+s*ζ < (15/2-m)*v)
    (hg : 11*(v-D) < 16*w) : False := by
  have h₁ := mul_le_mul_of_nonneg_right hm hv.le
  have h₂ := mul_le_mul_of_nonneg_right hs (show 0 ≤ w+2*D by linarith)
  have h₃ := congrArg (fun t : ℝ => s*t) ht
  linarith

theorem geometry {w v D θ ζ W V H₁ H₂ H E₁ E₂ : ℝ}
    (h₁ : W=2*w+θ) (h₂ : V=2*v+ζ) (ht : θ+ζ=2*D)
    (hh : H=w+E₁-θ/2) (hh' : H=v+E₂-ζ/2)
    (hx : E₁=H₁-w-max 0 (-θ)) (hy : E₂=H₂-v-max 0 (-ζ)) :
    H=H₁-|θ|/2 ∧ H=H₂-|ζ|/2 ∧
    W=2*w+2*D-ζ ∧ V=2*v+2*D-θ := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def] at hx hy ⊢
  split_ifs at * <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem upper {w v D W V θ ζ H M χ : ℝ}
    (h₁ : W=2*w+θ) (h₂ : V=2*v+ζ) (ht : θ+ζ=2*D)
    (hh : w-θ/2 ≤ H) (hh' : v-ζ/2 ≤ H)
    (hχ : χ+M+11*H ≤ 35*W/4+33*V/4)
    (hl : 8*W+2*V ≤ M) (hr : 3*W+8*V-2*v ≤ M) :
    2*χ ≤ -19*w+25*v+25*D ∧ 2*χ ≤ 23*w+23*D-17*v := by
  constructor <;> linarith

theorem jet {v n ξ A O x M X χ H : ℝ}
    (hv : 0<v) (hn : 0 ≤ n)
    (hi : 17*v-x+ξ-O-A < n*v)
    (hm : M-ξ ≤ A+O+v)
    (ho : x+O ≤ 3*v) (ha : A ≤ 3*v/2)
    (hp : 7*v ≤ M-A-O)
    (hh : 10*v ≤ 11*H-O)
    (hx : X ≤ A+O+v)
    (hc : n*(11*H+A-X) ≤ 17*χ) :
    18 < n ∧ 144*v < 17*χ := by
  have h : 18 < n := by
    apply (mul_lt_mul_iff_left₀ hv).mp
    linarith
  have h₁ : 8*v ≤ 11*H+A-X := by linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hn
  have h₃ := mul_lt_mul_of_pos_right h hv
  constructor <;> linarith

theorem jet_first {w n ξ A O x M X χ H : ℝ}
    (hw : 0<w)
    (hi : 17*w-x+ξ-O-A < n*w)
    (hm : M-ξ ≤ A+O+w)
    (ho : x+O ≤ 3*w) (ha : A ≤ w/2)
    (hp : 15*w/2 ≤ M-A-O)
    (hh : 11*w ≤ 11*H-O)
    (hx : X ≤ A+O+w)
    (hc : n*(11*H+A-X) ≤ 17*χ)
    (hn : 20<n → 21 ≤ n) :
    210*w ≤ 17*χ := by
  have h : 21 ≤ n := by
    apply hn
    apply (mul_lt_mul_iff_left₀ hw).mp
    linarith
  have h₁ : 10*w ≤ 11*H+A-X := by linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ n by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h hw.le
  linarith

theorem last {w v D θ ζ r χ : ℝ}
    (hv : 0<v) (ht : θ+ζ=2*D)
    (hr : r+2*ζ < 5*v/2)
    (hu : 2*χ ≤ -19*w+25*v+25*D ∧ 2*χ ≤ 23*w+23*D-17*v)
    (hj : 2*(w+θ) ≤ r → 144*v < 17*χ)
    (hl : r < 2*(w+θ) → w/2 > 2*θ-r ∧ 210*w ≤ 17*χ) :
    False := by
  have h : r < 2*(w+θ) := by by_contra! hn; have := hj hn; linarith
  obtain ⟨h₁,h₂⟩ := hl h
  linarith

#print axioms second
#print axioms large
#print axioms geometry
#print axioms upper
#print axioms jet
#print axioms jet_first
#print axioms last


theorem reduce {e m p s S T : ℤ}
    (he : 11 ≤ e) (hp : 2 ≤ p) (hm : 5 ≤ m)
    (hs : p ≤ s) (hm' : m+1 ≤ 3*p)
    (hS : S ≤ 40) (hT : T ≤ 40)
    (h : (3*e+2*p+s+1 ≤ S ∧ 2*(s+1) ≤ e-m) ∨ (3*e+2*s ≤ T ∧ 2*s ≤ m)) :
    (e=11 ∧ m=5 ∧ p=2 ∧ s=2) ∨
    (e=11 ∧ 6 ≤ m ∧ 3 ≤ s) ∨
    (e=12 ∧ m=5 ∧ p=2 ∧ s=2) := by omega

#print axioms reduce


theorem active {v w D θ ζ r : ℝ}
    (hv : 0<v) (hd : 0 ≤ D) (ht : θ+ζ=2*D)
    (hh : 11*(w-D) < 33*v/2)
    (hl : 2*θ-r < w/2) :
    -2*(v+ζ) < r := by linarith

#print axioms active

end ThreeCubesResearch.IX.DropJet
