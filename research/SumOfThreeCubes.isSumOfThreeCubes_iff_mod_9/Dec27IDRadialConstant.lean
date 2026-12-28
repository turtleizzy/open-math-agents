import Dec27IDRadialDegenerate

/-! In the difference pencil, under the squarefree condition, reaching
an integral point after two or more *repeated* tangents forces every
such tangent to reproduce the first tangent point. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

variable {n r s : ℤ}

theorem Rates.tail (R : Rates) (hl : R.l 0≠0)
    (h : R.m 0=R.l 0 ∨ R.m 0= -R.l 0) (i : ℕ) :
    R.m (i+1)=R.l (i+1) ∧ R.l (i+1) ≠ 0 := by
  induction i with
  | zero =>
    rw [R.nm,R.nl]
    unfold nextM nextL D gap
    rcases h with h|h <;> rw [h] <;> constructor
    · ring
    · rw [show 2*(R.l 0)^2+2*R.l 0*R.l 0-(R.l 0)^2=3*R.l 0^2 by ring]
      exact pow_ne_zero _ (mul_ne_zero (by decide) (pow_ne_zero _ hl))
    · ring
    · rw [show 2*(-R.l 0)^2+2*(-R.l 0)*R.l 0-(R.l 0)^2= -(R.l 0)^2 by ring]
      exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hl))
  | succ i ih =>
    rw [R.nm (i+1),R.nl (i+1),ih.1]
    unfold nextM nextL D gap
    constructor
    · ring
    · rw [show 2*(R.l (i+1))^2+2*R.l (i+1)*R.l (i+1)-(R.l (i+1))^2=
          3*R.l (i+1)^2 by ring]
      exact pow_ne_zero _ (mul_ne_zero (by decide) (pow_ne_zero _ ih.2))

theorem Chain.frozen (R : Chain n) (hn : n≠0) (hd : ∀ i, R.P i 3≠0)
    (hl : R.rates.l 0≠0)
    (hf : SquarefreeAway (n*R.P 1 3)) (hrs : IsCoprime r s)
    (hπ : ∀ j, Plane.In r s (R.P j)) (hp : ∀ p : ℕ, p.Prime → ∀ j, Primitive p (R.P j))
    {k : ℕ} (hk3 : 3≤k) (hk : Smooth (R.P k 3)) :
    ∀ i j, R.P 1 3*R.P (i+1) j=R.P (i+1) 3*R.P 1 j := by
  have h := R.stop hl hf hrs hπ hp hk3 hk
  have h0 := Plane.exceptional hn (hd _) (hd _) R.zero R.one R.tangent R.rate
    hl hrs (hπ _) (hπ _) h
  intro i j
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨hr,hℓ⟩ := R.rates.tail hl h0 i
    obtain ⟨ha,hb,ht,hq⟩ := R.data (i+1)
    have he := (Plane.degenerate hn (hd _) (hd _) ha hb ht hq hℓ hrs (hπ _) (hπ _)
      (by simp [hr])).2 j
    apply mul_left_cancel₀ (hd (i+1))
    linear_combination R.P 1 3*he+R.P (i+2) 3*ih

theorem Chain.first_smooth (R : Chain n)
    (hf : SquarefreeAway (n*R.P 1 3)) (hrs : IsCoprime r s)
    (hπ : ∀ j, Plane.In r s (R.P j)) (hp : ∀ p : ℕ, p.Prime → ∀ j, Primitive p (R.P j))
    {k : ℕ} (hk1 : 1≤k) (hk : Smooth (R.P k 3)) :
    Smooth (R.P 1 3) := by
  intro p pr h2 h3 he
  let _ : Fact p.Prime := ⟨pr⟩
  have hn : ¬ (p:ℤ)^3∣n := fun h =>
    hf p pr h2 h3 (dvd_mul_of_dvd_left ((pow_dvd_pow (p:ℤ) (by decide : 2≤3)).trans h) _)
  have hw := R.window h2 hn hrs hπ (hp p pr) hk1 (by
    rintro (_|i) hij hjk
    · omega
    rw [R.rates.nl,nextL]
    intro hz
    exact R.smooth hf hrs hπ hp (i:=i) hjk hk p pr h2 h3
      ((Nat.prime_iff_prime_int.mp pr).dvd_of_dvd_pow hz)) 1
  simp only [pow_one] at hw
  exact hk p pr h2 h3 (hw.mp he)

#print axioms Chain.frozen
#print axioms Chain.first_smooth

end ThreeCubesResearch.ID.Radial
