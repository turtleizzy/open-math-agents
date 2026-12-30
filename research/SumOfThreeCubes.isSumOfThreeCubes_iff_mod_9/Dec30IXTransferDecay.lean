import Dec30IXTransferMargin

/-! The extra integer bound and the contradiction from an infinite succession of changes. -/
namespace ThreeCubesResearch.IX.Transfer

set_option maxHeartbeats 1000000

variable {e w z t s y g : ℝ}

/-- Substituting the bound on the prime-to-p part of the shared
denominator into the size of the additional integer. -/
theorem bracketCap (a : Range e) (b : Edge w z t) (hy : 0 ≤ y)
    (hg : g ≤ U e-κ e*w-c e*y)
    (h : s ≤ max (-Δ e+2*U e*w+g-c e*t)
      (max (-Δ e+(2*τ e-1)*w+g+(1-c e)*z-t)
           (ρmax e-2*Δ e*w-y+(1-c e)*z-c e*t))) :
    Cap w z t s y := by
  unfold Cap
  have hw := b.w0
  have hz := b.z0
  have ht := b.t0
  have u1 := mul_nonneg (sub_nonneg.mpr a.u.le) hw
  have t1 := mul_nonneg (sub_nonneg.mpr a.tau.le) hw
  have t2 := mul_nonneg (sub_nonneg.mpr a.cLo.le) ht
  have z1 := mul_nonneg (sub_nonneg.mpr a.cLo.le) hz
  have y1 := mul_nonneg (sub_nonneg.mpr a.cLo.le) hy
  have d1 := mul_nonneg (sub_nonneg.mpr a.delta.le) hw
  have k1 := mul_nonneg (sub_nonneg.mpr a.kappa.le) hw
  have hr := a.rho
  have hr' : U e-Δ e = ρmax e := by unfold Δ ρmax; ring
  have h1 := min_le_left (146/100*w+64/100*y) (184/1000*w+y)
  have h2 := min_le_right (146/100*w+64/100*y) (184/1000*w+y)
  rcases le_max_iff.mp h with j|j
  · linarith
  rcases le_max_iff.mp j with j|j <;> linarith

/-- The denominator content minus the normalized resultant order
cannot stay nonnegative through such a sequence of changes. -/
theorem noCycle (a b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (change : ∀ i, b i+1/5000 ≤ a i/2)
    (transport : ∀ i, a (i+1) ≤ b i) : False := by
  have ha : ∀ i, (0:ℝ) ≤ a i := by
    intro i
    linarith [change i,hb i]
  have lower (i : ℕ) : a i+(i:ℝ)/5000 ≤ a 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [ha i,transport i,change i]
  obtain ⟨j,t⟩ := exists_nat_gt (5000*a 0)
  linarith [ha j,lower j]

#print axioms bracketCap
#print axioms noCycle

end ThreeCubesResearch.IX.Transfer
