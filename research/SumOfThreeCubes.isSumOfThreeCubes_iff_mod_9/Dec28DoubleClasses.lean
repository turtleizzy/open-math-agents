import Dec28DoublePoly

/-! Counting the exceptional classes after a fixed arithmetic change of variable. -/
namespace ThreeCubesResearch.CubicBalance

open EisensteinResidual QuadraticAlgebra Polynomial IntervalSift Finset
variable {p : ℕ} {K : ℤ}

noncomputable def diskBad (n y K : ℤ) (B : Eis) : Forbidden := fun p =>
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    univ.filter fun x : ZMod p => (diskPoly n y B p).eval (1+K*x)=0
  else ∅

theorem disk_mem (hp : p.Prime) (n y K x : ℤ) (B : Eis) :
    (x:ZMod p) ∈ diskBad n y K B p ↔
      (p:ℤ)∣(ResidualTransfer.D n ⟨1+K*x,y⟩ B).norm := by
  have : Fact p.Prime := ⟨hp⟩
  rw [diskBad,dif_pos hp,mem_filter,← disk_eval]
  simp

theorem disk_card (hp : p.Prime) (gt : 6<p) (h : ¬(p:ℤ)∣K) (n y : ℤ) (B : Eis) :
    (diskBad n y K B p).card≤6 := by
  have : Fact p.Prime := ⟨hp⟩
  have ne : (K:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have z : (diskPoly n y B p).roots.toFinset.card≤6 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (disk_degree ..))
  apply le_trans _ z
  apply card_le_card_of_injOn (fun x : ZMod p => 1+K*x)
  · intro x hx
    rw [mem_coe,diskBad,dif_pos hp,mem_filter] at hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (disk_ne hp gt n y B)).mpr hx.2)
  intro x _ z _ e
  exact mul_left_cancel₀ ne (add_left_cancel e)

#print axioms disk_mem
#print axioms disk_card

end ThreeCubesResearch.CubicBalance
