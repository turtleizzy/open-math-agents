import Dec27IDRadialBound

/-! Finite stopping theorem for the radial chain in the difference pencil.
The squarefree support condition concerns the product of the level and
the denominator of the first tangent, and is required only outside 6. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

def Exceptional (m l : ℤ) : Prop := m=l ∨ m = -l ∨ m = -2*l ∨ 4*m = -5*l
instance (m l : ℤ) : Decidable (Exceptional m l) := by unfold Exceptional; infer_instance

set_option maxHeartbeats 2000000 in
private theorem finite : ∀ t : Fin 5, ∀ j : Fin 13,
    let l : ℤ := (j.val:ℤ)-6
    let m : ℤ := (t.val:ℤ)-2-l
    l ≠ 0 → |D m l| ≤ 6 → D (nextM m l) (nextL m l) ≤ 6*(nextL m l)^2 →
    Exceptional m l := by decide +kernel

theorem exceptional_of_smooth {m l : ℤ} (hc : IsCoprime m l) (hl : l≠0)
    (hs : Smooth (D m l)) (hs' : Smooth (D (nextM m l) (nextL m l))) :
    Exceptional m l := by
  by_cases h : m=l
  · exact .inl h
  obtain ⟨ht,hj⟩ := short_sum hc hs hs' h
  rw [abs_le] at ht hj
  let t : Fin 5 := ⟨(m+l+2).toNat,by omega⟩
  let j : Fin 13 := ⟨(l+6).toNat,by omega⟩
  have hv : (j.val:ℤ)-6=l := by dsimp [j]; omega
  have hu : (t.val:ℤ)-2-l=m := by dsimp [t]; omega
  have b := finite t j
  dsimp only at b
  rw [hv,hu] at b
  have hn : D m l ≠ 0 := fun e => not_four hc (by rw [e]; exact dvd_zero _)
  exact b hl (small hc hs) (scaled_bound (pow_ne_zero 2 hn) hs')

def SquarefreeAway (x : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p:ℤ)∣2 → ¬ (p:ℤ)∣3 → ¬ (p:ℤ)^2∣x

variable {n r s : ℤ}

theorem Chain.smooth (R : Chain n)
    (hf : SquarefreeAway (n*R.P 1 3)) (hrs : IsCoprime r s)
    (hπ : ∀ j, Plane.In r s (R.P j)) (hp : ∀ p : ℕ, p.Prime → ∀ j, Primitive p (R.P j))
    {i k : ℕ} (hik : i+2≤k) (hk : Smooth (R.P k 3)) :
    Smooth (D (R.rates.m i) (R.rates.l i)) := by
  intro p pr h2 h3 hd
  let _ : Fact p.Prime := ⟨pr⟩
  have hn : ¬ (p:ℤ)^3∣n := fun h =>
    hf p pr h2 h3 (dvd_mul_of_dvd_left ((pow_dvd_pow (p:ℤ) (by decide : 2≤3)).trans h) _)
  exact hf p pr h2 h3 (R.necessary (t:=1) h2 h3 hn hrs hπ (hp p pr) hik
    (hk p pr h2 h3) (by simpa using hd))

theorem Chain.stop (R : Chain n) (hl : R.rates.l 0≠0)
    (hf : SquarefreeAway (n*R.P 1 3)) (hrs : IsCoprime r s)
    (hπ : ∀ j, Plane.In r s (R.P j)) (hp : ∀ p : ℕ, p.Prime → ∀ j, Primitive p (R.P j))
    {k : ℕ} (hk3 : 3≤k) (hk : Smooth (R.P k 3)) :
    Exceptional (R.rates.m 0) (R.rates.l 0) := by
  have h0 := R.smooth hf hrs hπ hp (i:=0) (by omega) hk
  have h1 := R.smooth hf hrs hπ hp (i:=1) hk3 hk
  rw [show 1=0+1 by rfl,R.rates.nm,R.rates.nl] at h1
  exact exceptional_of_smooth R.rates.initial hl h0 h1

#print axioms exceptional_of_smooth
#print axioms Chain.stop

end ThreeCubesResearch.ID.Radial
