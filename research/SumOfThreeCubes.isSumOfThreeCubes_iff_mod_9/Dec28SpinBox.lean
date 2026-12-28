import Dec26GCMatrix
import Dec26GridCubic
import Dec26GridNonzero
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.SetTheory.Cardinal.Finite

/-! A short vector in a three-dimensional integral lattice in a weighted box. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

abbrev Col := Fin 3 → ℤ

theorem lattice_card {T : Mat} (hd : T.det ≠ 0) :
    Nat.card (Col ⧸ LinearMap.range (toLin' T)) = T.det.natAbs := by
  have hi : Function.Injective (toLin' T) := mulVec_injective_of_det_ne_zero hd
  have h := (LinearMap.range (toLin' T)).natAbs_det_equiv
    (LinearEquiv.ofInjective (toLin' T) hi)
  change (LinearMap.det (toLin' T)).natAbs = _ at h
  rw [LinearMap.det_toLin'] at h
  exact h.symm

private theorem box_gap {a : ℕ} (i j : Fin (a+1)) :
    ((i.val:ℤ)-j.val).natAbs ≤ a := by omega

theorem box_point {T : Mat} (hd : T.det ≠ 0) (a b c : ℕ)
    (hbox : T.det.natAbs < (a+1)*((b+1)*(c+1))) :
    ∃ u : Col, T *ᵥ u ≠ 0 ∧ ((T *ᵥ u) 0).natAbs ≤ a ∧
      ((T *ᵥ u) 1).natAbs ≤ b ∧ ((T *ᵥ u) 2).natAbs ≤ c := by
  let L := LinearMap.range (toLin' T)
  let I := Fin (a+1) × Fin (b+1) × Fin (c+1)
  let v : I → Col := fun p => ![↑p.1.val,↑p.2.1.val,↑p.2.2.val]
  let f : I → Col ⧸ L := fun p => Submodule.Quotient.mk (v p)
  have hc : Nat.card (Col ⧸ L) = T.det.natAbs := lattice_card hd
  have : Finite (Col ⧸ L) :=
    Nat.finite_of_card_ne_zero (hc.symm ▸ (Int.natAbs_ne_zero.mpr hd))
  have hf : ¬Function.Injective f := by
    intro hi
    have h := Nat.card_le_card_of_injective f hi
    simp only [I, Nat.card_prod, Nat.card_fin, hc] at h
    exact hbox.not_ge h
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,he,hne⟩ := hf
  obtain ⟨u,hu⟩ := (Submodule.Quotient.eq L).mp he
  change T *ᵥ u = v i - v j at hu
  refine ⟨u, ?_⟩
  rw [hu]
  refine ⟨sub_ne_zero.mpr ?_,box_gap i.1 j.1,box_gap i.2.1 j.2.1,box_gap i.2.2 j.2.2⟩
  intro hh
  have e0 := congrFun hh 0
  have e1 := congrFun hh 1
  have e2 := congrFun hh 2
  simp [v] at e0 e1 e2
  exact hne (Prod.ext (Fin.ext e0) (Prod.ext (Fin.ext e1) (Fin.ext e2)))

private theorem cutoff (k m : ℕ) (hm : 0 < m) :
    ∃ a : ℕ, m*a^3 ≤ k ∧ k < m*(a+1)^3 := by
  have h : ∃ a : ℕ, k < m*(a+1)^3 := by
    refine ⟨k, lt_of_lt_of_le (Nat.lt_succ_self _) ?_⟩
    calc
      k+1 ≤ (k+1)^3 := Nat.le_self_pow (by decide) _
      _ ≤ m*(k+1)^3 := Nat.le_mul_of_pos_left _ hm
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => simp
  | succ u =>
    exact le_of_not_gt (Nat.find_min h (show u < Nat.find h by omega))

theorem weighted_box {T : Mat} (hd : T.det ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ u : Col, T *ᵥ u ≠ 0 ∧
      ((T *ᵥ u) 0).natAbs^3 ≤ m*T.det.natAbs ∧
      ((T *ᵥ u) 1).natAbs^3 ≤ T.det.natAbs ∧
      m*((T *ᵥ u) 2).natAbs^3 ≤ T.det.natAbs := by
  let D := T.det.natAbs
  obtain ⟨a,ha,ha'⟩ := cutoff (m*D) 1 (by decide)
  obtain ⟨b,hb,hb'⟩ := cutoff D 1 (by decide)
  obtain ⟨c,hc,hc'⟩ := cutoff D m hm
  simp only [one_mul] at ha ha' hb hb'
  have hp : D < (a+1)*((b+1)*(c+1)) := by
    by_contra! e
    have h : m*D*(D*D) < m*D*(D*D) := by
      calc
        m*D*(D*D) < (a+1)^3*((b+1)^3*(m*(c+1)^3)) := by gcongr
        _ = m*((a+1)*((b+1)*(c+1)))^3 := by ring
        _ ≤ m*D^3 := by gcongr
        _ = _ := by ring
    exact lt_irrefl _ h
  obtain ⟨u,h0,h1,h2,h3⟩ := box_point hd a b c hp
  refine ⟨u,h0,le_trans ?_ ha,le_trans ?_ hb,le_trans ?_ hc⟩ <;> gcongr

end ThreeCubesResearch.Spin
