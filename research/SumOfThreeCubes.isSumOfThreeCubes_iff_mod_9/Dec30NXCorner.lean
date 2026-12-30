import Dec30NXBivariate

/-! Ten coefficient conditions admit a multiplier of degree at most ten. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Root.Runge

def corner : Fin 10 → ℕ × ℕ :=
  ![(1,10),(2,9),(2,10),(3,8),(3,9),(3,10),(4,7),(4,8),(4,9),(4,10)]

theorem corner_all : ∀ i : Fin 5, ∀ j : Fin 11, 10 < i.val+j.val →
    ∃ k : Fin 10, corner k=(i.val,j.val) := by decide

noncomputable def obstruction (M : Bi) : degreeLT ℚ 11 →ₗ[ℚ] (Fin 10 → ℚ) where
  toFun f k := (f.val*M.coeff (corner k).1).coeff (corner k).2
  map_add' f g := by
    ext k
    simp [add_mul]
  map_smul' c f := by
    ext k
    simp

theorem multiplier (M : Bi) : ∃ S : ℚ[X], S≠0 ∧ S ∈ degreeLT ℚ 11 ∧
    ∀ i<5, ∀ j≤10, 10 < i+j → (S*M.coeff i).coeff j=0 := by
  let e := (degreeLTEquiv ℚ 11).symm
  let L := (obstruction M).comp e.toLinearMap
  have bad : L.ker≠⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨v,hv,nz⟩ := L.ker.ne_bot_iff.mp bad
  have hi : (e v).val≠0 := by
    intro z
    exact nz ((map_eq_zero_iff e e.injective).mp (Subtype.ext z))
  refine ⟨(e v).val,hi,(e v).property,?_⟩
  intro i hi j hj ij
  obtain ⟨k,hk⟩ := corner_all ⟨i,hi⟩ ⟨j,by omega⟩ ij
  have he := congrFun (LinearMap.mem_ker.mp hv) k
  change ((e v).val*M.coeff (corner k).1).coeff (corner k).2=0 at he
  rw [hk] at he
  exact he

theorem adjusted (M : Bi) : ∃ (D : ℕ) (S : ℚ[X]), D≤10 ∧ S.coeff 0≠0 ∧
    ∀ i<5, ∀ j≤D, D < i+j → (S*M.coeff i).coeff j=0 := by
  obtain ⟨U,hu,hd,kill⟩ := multiplier M
  obtain ⟨S,he,hs⟩ := U.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hu 0
  rw [map_zero,sub_zero] at he hs
  let t := U.rootMultiplicity 0
  have gt : t≤10 := by
    by_contra! gt
    have zz := (degree_lt_iff_coeff_zero U 11).mp (mem_degreeLT.mp hd) t gt
    rw [he,show t=0+t by omega,coeff_X_pow_mul] at zz
    exact hs (X_dvd_iff.mpr zz)
  refine ⟨10-t,S,by omega,fun h => hs (X_dvd_iff.mpr h),?_⟩
  intro i hi j hj ij
  have h := kill i hi (j+t) (by omega) (by omega)
  rw [he,mul_assoc,coeff_X_pow_mul] at h
  exact h

#print axioms multiplier
#print axioms adjusted
end Root.Runge

end ThreeCubesResearch.NX
