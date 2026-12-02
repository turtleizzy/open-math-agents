import CubicGapExceptionalPellReturns

/-! An orbit-level strict contraction, with fixed raw gap, simultaneous
content and arbitrary retained congruences, from an exceptional conic seed. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalContractingOrbit
open Topology Filter CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry CubicGapExceptionalHeight
open CubicGapExceptionalPellReturns

theorem orbit (a b c d k i j l m G A : ℤ) (gp : 0≤G) (ap : 0<A) (kn : k≠0)
    (nf : CubicGapOrbit.Nonvanishing a b c d) (s₀ t₀ : ℝ) (non : cubic (a:ℝ) b c d s₀ t₀≠0)
    (simple : ∀ x y : ℝ, (x≠0 ∨ y≠0) → cubic (a:ℝ) b c d x y=0 →
      dx (a:ℝ) b c x y≠0 ∨ dy (b:ℝ) c d x y≠0) :
    ∃ L : ℝ, 0<L ∧ ∀ᶠ w : ℝ×ℝ in 𝓝 (s₀,t₀), ∀ (s t r u₀ v₀ g M : ℤ) (ell : ℝ), ell≠0 →
      (s:ℝ)=ell*w.1 → (t:ℝ)=ell*w.2 → L<(height s t:ℝ) →
      0<CubicGapDirections.hessian a b c d s t → ¬IsSquare (CubicGapDirections.hessian a b c d s t) →
      (u₀≠0 ∨ v₀≠0) → 0<M → g∣M →
      k*polar a b c d s t u₀ v₀=r^2*level a b c d k s t → (height s t)^3≤G*|g| →
      g∣linear₁ a b c d k s t u₀ v₀ → g∣linear₂ a b c d k s t u₀ v₀ →
      ∀ B : ℝ, ∃ x y u v : ℤ, M∣x-u₀ ∧ M∣y-v₀ ∧
        k*polar a b c d s t x y=r^2*level a b c d k s t ∧
        linear₁ a b c d k s t x y=g*u ∧ linear₂ a b c d k s t x y=g*v ∧
        let plus := cubic a b c d (x+r*s) (y+r*t)
        let minus := cubic a b c d (x-r*s) (y-r*t)
        k*(plus-minus)=2*r^3*(level a b c d k s t+k*cubic a b c d s t) ∧
        B<(min |plus| |minus|:ℝ) ∧
        A*|cubic a b c d (i*u+j*v) (l*u+m*v)| < min |plus| |minus| := by
  obtain ⟨L,Lp,grow⟩ := CubicGapExceptionalForwardHeight.contraction a b c d k i j l m G A gp ap kn s₀ t₀ non simple
  obtain ⟨δ,dp,lower⟩ := CubicGapExceptionalRealHeight.lower (a:ℝ) b c d s₀ t₀ non simple
  refine ⟨L,Lp,?_⟩
  filter_upwards [grow,lower] with w hw low
  intro s t r u₀ v₀ g M ell en hs ht shift pos ns nz modpos divides seed mass f₁ f₂ B
  have kr : (k:ℝ)≠0 := by exact_mod_cast kn
  obtain ⟨T,future⟩ := eventually_atTop.mp (hw s t r ell en hs ht shift)
  obtain ⟨T₁,add⟩ := eventually_atTop.mp (low s t r k ell en kr hs ht)
  obtain ⟨T₂,sub⟩ := eventually_atTop.mp (low s t (-r) k ell en kr hs ht)
  let Z := max (max T T₁) (max T₂ (max 1 (B/δ)))
  obtain ⟨x,y,cx,cy,level_eq,high⟩ := unbounded nf pos ns nz modpos Z
  let H : ℝ := height x y
  have gT : T≤H := by dsimp [Z,H] at *; grind
  have gT₁ : T₁≤H := by dsimp [Z,H] at *; grind
  have gT₂ : T₂≤H := by dsimp [Z,H] at *; grind
  have h1 : 1<H := by dsimp [Z,H] at *; grind
  have hB : B/δ<H := by dsimp [Z,H] at *; grind
  have big : B<δ*H^3 := by
    have d := (div_lt_iff₀ dp).mp hB
    have pow : H≤H^3 := by nlinarith [sq_nonneg (H-1)]
    nlinarith [mul_le_mul_of_nonneg_left pow dp.le]
  have eqn : k*polar a b c d s t x y=r^2*level a b c d k s t := level_eq ▸ seed
  obtain ⟨⟨u,eu⟩,⟨v,ev⟩⟩ := congr_matrix (divides.trans cx) (divides.trans cy) f₁ f₂
  refine ⟨x,y,u,v,cx,cy,eqn,eu,ev,gap_fixed _ _ _ _ _ _ _ _ _ _ eqn,?_,future H gT x y g u v rfl eqn mass eu ev⟩
  have hh : max |(x:ℝ)| |(y:ℝ)|=H := by simp [H,height]
  have eqr : (k:ℝ)*polar (a:ℝ) b c d s t x y=(r:ℝ)^2*level (a:ℝ) b c d k s t := by
    dsimp [level,polar] at eqn ⊢; exact_mod_cast eqn
  have p := big.trans (add H gT₁ x y hh eqr)
  have q := big.trans (sub H gT₂ x y hh (by simpa using eqr))
  simp only [neg_mul,←sub_eq_add_neg] at q
  simpa [cubic] using (lt_min p q)

#print axioms orbit
end ThreeCubesResearch.CubicGapExceptionalContractingOrbit
