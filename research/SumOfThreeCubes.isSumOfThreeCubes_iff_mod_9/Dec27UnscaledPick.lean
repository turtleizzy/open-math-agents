import Dec27UnscaledLead
import Dec27UnscaledDense

/-! Attaining an open set of pairs of real leading ratios on a single
integral progression after the exchanges. -/
noncomputable section
namespace ThreeCubesResearch.Unscaled
open Filter Topology NormGrid
open Dickson (Lead)

def rate (d q c l : ℤ) : ℝ := (↑(P c l):ℝ)/coeff d q c l
def lim (n d q c l z x : ℤ) : ℝ :=
  ((x:ℝ)/↑(B n q c l z))*(↑(h n q c l):ℝ)^3*rate d q c l

variable {n m d q c l G t₀ a b e f j v : ℤ}

private theorem exchange_lim {T : ℕ → ℤ} (H : Chart n m d q c l G t₀ a b e f)
    (hj : j≠0) (A : Lead 6 (fun i => B n q c l (T i)) ((h n q c l*j^2)^3))
    (r s k w : ℤ) :
    Tendsto (fun i : ℕ => lim n d q c l (T i) (bin n (path r k w i) s)) atTop
      (𝓝 (rate d q c l*((w:ℝ)/j^2)^3)) := by
  have nh := H.nonzero.2
  have u := (lead_bin n r s k w).ratio A (pow_ne_zero _ (mul_ne_zero nh (pow_ne_zero _ hj)))
  have z := (u.mul_const ((↑(h n q c l):ℝ)^3)).mul_const (rate d q c l)
  have hh : (↑(h n q c l):ℝ)≠0 := by exact_mod_cast nh
  have jj : (j:ℝ)≠0 := by exact_mod_cast hj
  push_cast at z
  have eq : (w:ℝ)^3/((↑(h n q c l):ℝ)*j^2)^3*(↑(h n q c l):ℝ)^3*rate d q c l =
      rate d q c l*((w:ℝ)/j^2)^3 := by field_simp
  rw [eq] at z
  exact z

theorem Chart.pick (H : Chart n m d q c l G t₀ a b e f) (nm : m≠0) (hm : 3∣m)
    {U : Set (ℝ × ℝ)} (hu : IsOpen U) (hz : U.Nonempty) :
    ∃ v x y : ℤ, v ≡ t₀ [ZMOD G] ∧ Pair n m q c l G a b e f v x y ∧
      (lim n d q c l v x, lim n d q c l (-v) y) ∈ U := by
  have nc : rate d q c l ≠ 0 :=
    div_ne_zero (by exact_mod_cast H.np) (by exact_mod_cast H.nonzero.1)
  obtain ⟨⟨_,_⟩,mU⟩ := hz
  obtain ⟨j,w₁,w₂,hj,mem⟩ := dense nc hu mU
  obtain ⟨v,hv,av⟩ := H.start nm
  obtain ⟨r,s,k,u,w,l',M,nM,hM⟩ := H.supply nm hm hv av j w₁ w₂
  have l₁ := exchange_lim H hj (lead_side n q c l j v) r s k w₁
  have l₂ := exchange_lim H hj (lead_other n q c l j v) u w l' w₂
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((l₁.prodMk_nhds l₂).eventually (hu.eventually_mem mem))
  obtain ⟨i,iJ,hi⟩ := Dickson.high_mod M nM 0 J
  have pr := hM i (Int.modEq_zero_iff_dvd.mp hi)
  exact ⟨_,_,_,pr.1,pr.2,hJ i iJ⟩

#print axioms Chart.pick
end ThreeCubesResearch.Unscaled
