import Dec30IXDelay

/-! Arithmetic of a strict degree drop at an active terminal denominator. -/
namespace ThreeCubesResearch.IX.DropBound

/-- Parameters at the following zero run, when the two slopes apply. -/
theorem shape {a e f d k u : ℤ}
    (hd : 3*f=d+a-1) (hd' : d ≤ 19)
    (hf : f < a-1) (he : e < f)
    (hk : a < 2*k) (hk' : 3*k ≤ f+a+1)
    (hu : a ≤ 2*u) (hu' : 3*u+1 ≤ e+a)
    (hs : (4*k-2*a-1)*(4*e-2*a+1)=(4*u-2*a+1)*(4*f-2*a+3)) :
    f=e+2 ∧ a=2*e-2 ∧ d=e+9 ∧ 6 ≤ e ∧ e ≤ 10 := by
  let i := 2*k-a
  let j := 2*u-a
  let r := 2*e-a
  let h := f-e
  have h₁ : 1 ≤ i ∧ i ≤ 3 ∧ 0 ≤ j ∧ j ≤ 2 := by
    unfold i j
    omega
  have ht : (i-j-1)*(2*r+1)=(2*j+1)*(2*h+1) := by
    unfold i j r h
    linarith
  have h₂ : i ≥ j+2 := by
    by_contra! hneg
    have hr : 0 ≤ 2*r+1 := by unfold r; omega
    have hh : 1 ≤ h := by unfold h; omega
    have hneg' := mul_nonpos_of_nonpos_of_nonneg
      (show i-j-1 ≤ 0 by omega) hr
    have hp := mul_pos (show 0 < 2*j+1 by omega) (show 0 < 2*h+1 by omega)
    omega
  have h₃ : i=j+2 := by unfold i j at *; omega
  rw [h₃] at ht
  have h₄ : j=0 ∨ j=1 := by omega
  rcases h₄ with hj | hj <;> rw [hj] at ht <;> norm_num at ht <;>
    unfold r h at ht <;> unfold j at hj <;> omega

theorem large {d f g e K U : ℤ}
    (he : 6 ≤ e) (he' : e ≤ 10)
    (hd : d=e+9) (hf : f=e+2) (hg : g ≤ 10)
    (hcov : (2*d+1)*f+(2*d-1)*g ≤ 7*f*g)
    (hK : 2*d+1 < 4*K) (hK' : K ≤ g)
    (hU : 2*d-1 < 4*U) (hU' : U ≤ f)
    (hs : (4*K-2*d-1)*(4*f-2*d+1)=(4*U-2*d+1)*(4*g-2*d-1))
    (hp : (4*K-2*d-1)*(4*U-2*d+1)*g*f ≤
       max g f * (7*g*f-(2*d+1)*f-(2*d-1)*g) * ((4*K-2*d-1)+(4*U-2*d+1))) :
    g=10 ∧ e=6 := by
  subst d f
  have hg' : g=10 := by
    interval_cases e <;> norm_num at hcov <;> omega
  subst g
  interval_cases e
  · exact ⟨rfl,rfl⟩
  all_goals
    have : K=10 := by norm_num at hs; omega
    subst K
  all_goals norm_num at hp; omega

#print axioms shape
#print axioms large

theorem full {z d g f a e u v : ℤ}
    (hz : 3*g=z+d-1) (hz₁ : g+2 ≤ z)
    (hv : z ≤ 2*v) (hv' : 3*v+1 ≤ g+z)
    (hg : g ≤ 10)
    (hd : 3*f=d+a-1) (ha : 6 ≤ a)
    (hf : f=a-1) (he : e < f)
    (hu : a ≤ 2*u) (hu' : 3*u+1 ≤ e+a)
    (hcov : (2*d+1)*f+(2*d-1)*g ≤ 7*f*g) :
    g=7 ∧ z=12 ∧ d=10 ∧ e=4 := by
  have h : d=2*f := by omega
  subst d
  have hlo : 5 ≤ f := by omega
  have hhi : f ≤ 9 := by omega
  interval_cases f <;> norm_num at hcov <;> omega

/-- A strict drop with an active denominator reversing at positive
Y-order and a small incoming multiplicity. -/
structure Data (z d b g : ℤ) : Prop where
  input : ∃ a e f k u v K U : ℤ,
    3*g=z+d-1 ∧ g+2 ≤ z ∧ z ≤ 2*v ∧ 3*v+1 ≤ g+z ∧
    3*f=d+a-1 ∧ 3*e=b+a-1 ∧ 6 ≤ a ∧ f ≤ a-1 ∧ e < f ∧
    a < 2*k ∧ 3*k ≤ f+a+1 ∧ a ≤ 2*u ∧ 3*u+1 ≤ e+a ∧
    (2*d+1)*f+(2*d-1)*g ≤ 7*f*g ∧
    (f < a-1 → (4*k-2*a-1)*(4*e-2*a+1)=(4*u-2*a+1)*(4*f-2*a+3)) ∧
    2*d+1 < 4*K ∧ K ≤ g ∧ 2*d-1 < 4*U ∧ U ≤ f ∧
    (4*K-2*d-1)*(4*f-2*d+1)=(4*U-2*d+1)*(4*g-2*d-1) ∧
    (4*K-2*d-1)*(4*U-2*d+1)*g*f ≤
       max g f * (7*g*f-(2*d+1)*f-(2*d-1)*g) * ((4*K-2*d-1)+(4*U-2*d+1))

theorem cases_small {z d b g : ℤ} (h : Data z d b g) (hg : g ≤ 10) :
    (g=7 ∧ z=12 ∧ d=10 ∧ b=7) ∨ (g=10 ∧ z=16 ∧ d=15 ∧ b=9) := by
  obtain ⟨a,e,f,k,u,v,K,U,hz,hz₁,hv,hv',hd,hb,ha,hf,he,hk,hk',hu,hu',
    hcov,hzero,hK,hK',hU,hU',hs,hp⟩ := h.input
  rcases hf.eq_or_lt with hf|hf
  · have := full hz hz₁ hv hv' hg hd ha hf he hu hu' hcov
    omega
  · obtain ⟨hf₁,ha₁,hd₁,he₁,he₂⟩ := shape hd (by omega) hf he hk hk' hu hu' (hzero hf)
    have := large he₁ he₂ hd₁ hf₁ hg hcov hK hK' hU hU' hs hp
    omega

#print axioms full
#print axioms cases_small


/-- A small incoming multiplicity at a strict drop implies that
the immediately preceding step is itself a strict drop from label 1
with larger incoming multiplicity. The hypotheses use label s at
the preceding positive law and degree d₀ there. -/
theorem previous {z d b g v k f d₀ s : ℤ}
    (h : Data z d b g) (hg : g ≤ 10)
    (hv : z ≤ 2*v) (hv' : 3*v+1 ≤ g+z)
    (hk : z < 2*k) (hk' : 3*k ≤ f+z+1)
    (hd₀ : 3*f = z+d₀-1)
    (hs : s ≤ 2)
    (hs₀ : s ≤ 0 → g < z-1 → z ≤ 9)
    (hs₂ : s=2 → f=k)
    (heq : s=1 → f=g → g<z-1 →
      (4*k-2*z-1)*(4*g-2*z+1)=(4*v-2*z+1)*(4*g-2*z+3))
    (hp : s=1 → d < d₀ → ∃ z' g' : ℤ, Data z' d₀ d g') :
    s=1 ∧ d < d₀ ∧ ∃ z' g' : ℤ, Data z' d₀ d g' ∧ 11 ≤ g' := by
  have c := cases_small h hg
  have h₁ : s=1 := by omega
  have h₂ : d<d₀ := by
    by_contra! h'
    have hfg : f=g := by omega
    exact ThreeCubesResearch.IX.Delay.no_tie (by omega) hv (heq h₁ hfg (by omega))
  obtain ⟨z',g',h'⟩ := hp h₁ h₂
  refine ⟨h₁,h₂,z',g',h',?_⟩
  by_contra! hg'
  have := cases_small h' (by omega)
  omega

#print axioms previous

/-- The last order one also forces an earlier strict drop when
the incoming multiplicity is large. -/
theorem order_one {z d g p v k f d₀ s : ℤ}
    (hg : 11 ≤ g)
    (hp : p=1) (hpg : g=p+v)
    (hv : z ≤ 2*v) (hv' : 3*v+1 ≤ g+z)
    (hk : z < 2*k) (hk' : 3*k ≤ f+z+1)
    (hd : 3*g = z+d-1) (hd₀ : 3*f = z+d₀-1)
    (hs : s ≤ 2)
    (hs₀ : s ≤ 0 → g < z-1 → z ≤ 9)
    (hs₂ : s=2 → f=k) :
    z=2*g-2 ∧ s=1 ∧ d<d₀ := by omega

/-- Among a degree-bounded list of steps with marked drops, take
the first mark after a sufficiently long padding on the left.
Here 'need' indicates a mark that forces a preceding mark. -/
theorem locate {D : ℤ} {N u : ℕ} {d : ℕ → ℤ} {mark need : ℕ → Prop}
    (hd : ∀ i ≤ N, 0 < d i ∧ d i ≤ D)
    (hm : ∀ i < N, mark i → d (i+1) < d i)
    (hp : ∀ i < N, 0 < i → mark i → need i → mark (i-1))
    (hu : u < N) (hu' : D ≤ (u:ℤ)) (hu'' : mark u) :
    ∃ i ≤ u, mark i ∧ ¬ need i := by
  by_contra! h
  have chain : ∀ j ≤ u, mark (u-j) ∧ d u + (j:ℤ) ≤ d (u-j) := by
    intro j
    induction j with
    | zero => simp [hu'']
    | succ j ih =>
      intro hj
      obtain ⟨hm',hd'⟩ := ih (by omega)
      have h₁ := hp (u-j) (by omega) (by omega) hm' (h _ (by omega) hm')
      have h₂ := hm (u-j-1) (by omega) h₁
      rw [show u-j-1+1=u-j by omega] at h₂
      rw [show u-(j+1)=u-j-1 by omega]
      exact ⟨h₁,by omega⟩
  have h₁ := hd (u-u) (by omega)
  have h₂ := hd u (by omega)
  have h₃ := chain u le_rfl
  omega

#print axioms order_one
#print axioms locate

end ThreeCubesResearch.IX.DropBound
