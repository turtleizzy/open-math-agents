import PrimeDenominatorClasses
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Basic

/-! The shrinking boxes in Heath-Brown and Moroz (2004), Theorem 2:
the finite prime-counting function counts distinct positive primes, and the
image of a shrinking box under any fixed affine linear map has a limiting direction. -/
namespace ThreeCubesResearch.HBMTranslatedBoxes
open Filter Topology
open scoped BigOperators

noncomputable def eta (c X : ℝ) := (Real.log X)^(-c)
noncomputable def window (c X : ℝ) : Finset ℤ :=
  Finset.Ioc ⌊X⌋ ⌊X*(1+eta c X)⌋
noncomputable def primeSet (P : ℤ → ℤ → ℤ) (c X : ℝ) : Finset ℤ :=
  (((window c X) ×ˢ (window c X)).image (fun v => P v.1 v.2)).filter
    (fun z : ℤ => 0<z ∧ z.natAbs.Prime)

theorem mem_window {c X : ℝ} {x : ℤ} :
    x ∈ window c X ↔ X < x ∧ (x:ℝ) ≤ X*(1+eta c X) := by
  simp [window,Int.floor_lt,Int.le_floor]

theorem mem_primeSet {P c X} {p : ℤ} :
    p∈primeSet P c X ↔ 0<p ∧ p.natAbs.Prime ∧ ∃ x y : ℤ,
    (X<x ∧ (x:ℝ)≤X*(1+eta c X)) ∧ (X<y ∧ (y:ℝ)≤X*(1+eta c X)) ∧ P x y=p := by
  classical
  simp only [primeSet,Finset.mem_filter,Finset.mem_image,Finset.mem_product,mem_window]
  constructor
  · rintro ⟨⟨⟨x,y⟩,⟨hx,hy⟩,hp⟩,hpos,hprime⟩
    exact ⟨hpos,hprime,x,y,hx,hy,hp⟩
  · rintro ⟨hpos,hprime,x,y,hx,hy,hp⟩
    exact ⟨⟨(x,y),⟨hx,hy⟩,hp⟩,hpos,hprime⟩

theorem eta_tendsto {c : ℝ} (hc : 0<c) : Tendsto (eta c) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop

/-- A lattice point chosen in each large shrinking interval has coordinate ratio tending to one. -/
theorem coordinate_ratio {c : ℝ} (hc : 0<c) {x : ℝ → ℤ}
    (hx : ∀ᶠ X in atTop, x X ∈ window c X) :
    Tendsto (fun X => (x X : ℝ)/X) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=fun X => (x X:ℝ)/X)
    (g:=fun _ => (1:ℝ)) (h:=fun X => 1+eta c X) tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (eta_tendsto hc))
  · filter_upwards [hx,eventually_gt_atTop (0:ℝ)] with X hX hp
    exact (le_div_iff₀ hp).2 (by simpa using (mem_window.1 hX).1.le)
  · filter_upwards [hx,eventually_gt_atTop (0:ℝ)] with X hX hp
    exact (div_le_iff₀ hp).2 (by simpa [mul_comm] using (mem_window.1 hX).2)

theorem translated_coordinate {c : ℝ} (hc : 0<c) {x : ℝ → ℤ}
    (hx : ∀ᶠ X in atTop, x X ∈ window c X) (r M : ℝ) (hM : M≠0) :
    Tendsto (fun X => (r+M*(x X : ℝ))/(M*X)) atTop (𝓝 1) := by
  have hr : Tendsto (fun X : ℝ => (r/M)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := hr.add (coordinate_ratio hc hx)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hp
  field_simp [hM,hp.ne']

/-- Arbitrary integer rows may be used here via their real casts; two rows
give convergence to U(1,1) after translation by a fixed residue vector. -/
theorem row_direction {c : ℝ} (hc : 0<c) {x y : ℝ → ℤ}
    (hx : ∀ᶠ X in atTop, x X ∈ window c X) (hy : ∀ᶠ X in atTop, y X ∈ window c X)
    (m n r s M : ℝ) (hM : M≠0) :
    Tendsto (fun X => (m*(r+M*(x X:ℝ))+n*(s+M*(y X:ℝ)))/(M*X))
      atTop (𝓝 (m+n)) := by
  have h := ((tendsto_const_nhds (x:=m)).mul (translated_coordinate hc hx r M hM)).add
    ((tendsto_const_nhds (x:=n)).mul (translated_coordinate hc hy s M hM))
  simp only [mul_one] at h
  exact h.congr (fun X => by ring)

#print axioms row_direction
end ThreeCubesResearch.HBMTranslatedBoxes
