import Dec29ICNTrack

/-! The irrational weight of a Laurent polynomial. The two outer
width inequalities force positive growth for each nonconstant entry. -/
namespace ThreeCubesResearch.ICN
open Filter Real

theorem rho_irr : Irrational rho := by
  have h : Irrational (√5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  rw [irrational_iff_ne_rational]
  intro a b hb e
  apply h.ne_rational (2*a-3*b) b
  have t : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  unfold rho at e
  apply (eq_div_iff t).mpr
  push_cast
  linarith [(eq_div_iff t).mp e]

theorem rho_pos : 0 < rho := by linarith [rho_bounds.1]

noncomputable def weight (u : ℤ × ℤ) : ℝ := (u.1:ℝ)*rho + u.2

theorem injective_weight : Function.Injective weight := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [weight] at h
  have t : i=k := by
    by_contra ht
    apply rho_irr.ne_rational (l-j) (i-k)
    apply (eq_div_iff (show ((i-k:ℤ):ℝ) ≠ 0 by exact_mod_cast sub_ne_zero.mpr ht)).mpr
    push_cast
    linarith
  subst k
  have : j=l := by exact_mod_cast add_left_cancel h
  simp [this]

/-- The width conditions at the two coordinate divisors. -/
def Outer (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ i j x y : ℤ,
    (∀ p ∈ S, i ≤ p.1 ∧ j ≤ p.2) ∧ (i,x) ∈ S ∧ (y,j) ∈ S ∧
      j-3*i ≤ x ∧ i-3*j ≤ y

theorem Outer.positive {S : Finset (ℤ × ℤ)} (a : Outer S)
    (h : ∃ p ∈ S, p ≠ (0,0)) : ∃ p ∈ S, 0 < weight p := by
  obtain ⟨i,j,x,y,b,c,d,e,f⟩ := a
  have e' : (j:ℝ)-3*i ≤ x := by exact_mod_cast e
  have f' : (i:ℝ)-3*j ≤ y := by exact_mod_cast f
  by_contra! hw
  have t := hw _ c
  have u := hw _ d
  simp only [weight] at t u
  have m : (j:ℝ)*rho = i := by
    have v := mul_le_mul_of_nonneg_right (show (i:ℝ)*rho + (j-3*i) ≤ 0 by linarith) rho_pos.le
    have l := mul_le_mul_of_nonneg_right f' rho_pos.le
    have k := congrArg (fun a => (i:ℝ)*a) rho_eq
    have r := congrArg (fun a => (j:ℝ)*a) rho_eq
    have hi : (j:ℝ)*rho ≤ i := by linarith
    have hj := mul_le_mul_of_nonneg_right (show ((i:ℝ)-3*j)*rho+j ≤ 0 by linarith)
      (show 0 ≤ 3-rho by linarith [rho_bounds.2])
    linarith
  have j0 : j=0 := by
    by_contra p
    exact rho_irr.ne_rational i j
      ((eq_div_iff (by exact_mod_cast p : (j:ℝ)≠0)).mpr (by linarith))
  subst j
  have i0 : i=0 := by simpa using m.symm
  subst i
  obtain ⟨⟨k,l⟩,hk,hl⟩ := h
  obtain ⟨kb,lb⟩ := b _ hk
  have wk := hw _ hk
  simp only [weight] at wk
  have k' : (0:ℝ) ≤ k := by exact_mod_cast kb
  have l' : (0:ℝ) ≤ l := by exact_mod_cast lb
  have k0 : k=0 := by
    by_contra kn
    have kp := lt_of_le_of_ne k' (Ne.symm (show (k:ℝ)≠0 by exact_mod_cast kn))
    linarith [mul_pos kp rho_pos]
  subst k
  have l0 : l=0 := by
    norm_num at wk
    exact le_antisymm wk lb
  exact hl (by simp [l0])

noncomputable def laurent (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℝ) (x y : ℝ) : ℝ :=
  ∑ u ∈ S, b u * x^u.1 * y^u.2

theorem laurent_top {S : Finset (ℤ × ℤ)} (hne : S.Nonempty)
    {b : ℤ × ℤ → ℝ} (hb : ∀ u ∈ S, b u ≠ 0)
    {L x y : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hx : Track L x rho)
    (hy : Track L y 1) :
    ∃ u ∈ S, (∀ v ∈ S, weight v ≤ weight u) ∧
      Track L (fun i => laurent S b (x i) (y i)) (weight u) := by
  obtain ⟨u,hu,hm⟩ := S.exists_max_image weight hne
  refine ⟨u,hu,hm,Track.sum (A:=fun v i => b v * x i ^ v.1 * y i ^ v.2)
    (W:=weight) hL hu ?_ ?_⟩
  · intro v hv
    have k := ((Track.const (hb v hv) L).mul (hx.zpow v.1)).mul (hy.zpow v.2)
    simpa only [zero_add,mul_one,weight] using k
  intro v hv hn
  exact lt_of_le_of_ne (hm v hv) (fun eq => hn (injective_weight eq))

theorem laurent_positive {S : Finset (ℤ × ℤ)} (a : Outer S) (h : ∃ p ∈ S, p ≠ (0,0))
    {b : ℤ × ℤ → ℝ} (hb : ∀ u ∈ S, b u ≠ 0)
    {L x y : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hx : Track L x rho)
    (hy : Track L y 1) :
    ∃ w : ℝ, 0 < w ∧ Track L (fun i => laurent S b (x i) (y i)) w := by
  obtain ⟨u,hu,hp⟩ := a.positive h
  obtain ⟨v,_,hv,ht⟩ := laurent_top ⟨u,hu⟩ hb hL hx hy
  exact ⟨_,hp.trans_le (hv u hu),ht⟩

#print axioms injective_weight
#print axioms Outer.positive
#print axioms laurent_positive
end ThreeCubesResearch.ICN
