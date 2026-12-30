import Dec29FXAllDirection
import Dec29FXMeshContact
import Dec29SevenRank

/-! Counting primitive points in one congruence line, including the thin range. -/
namespace ThreeCubesResearch.FX.Quartic
open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh ThreeCubesResearch.FX.AllMetric
open ThreeCubesResearch.MeshContact

variable {u v w : Vec} {a b R : ℤ} {d : ℕ}

theorem parallel_pair (hu : primitive u) (hv : primitive v) (h : cross u v = 0) :
    u = v ∨ u = -v := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  have eq := primitive_multiple hy h
  have z : dot y u * dot x v = 1 := by
    have z := congrArg (dot x) eq
    rw [dot_scale,hx] at z
    exact z.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one z with p | p
  · left
    simpa [p] using eq
  · right
    simpa [p] using eq

theorem cross_lower (hu : line d a b u) (hv : line d a b v) (h : cross u v ≠ 0) :
    (d:ℤ) ≤ sz (cross u v) := by
  obtain ⟨i,hi⟩ := exists_coord h
  obtain ⟨x,hx,-⟩ := line_cross hu hv
  have hd : (d:ℤ) ∣ cross u v i := ⟨x i, by rw [hx]; rfl⟩
  exact (Int.le_of_dvd (abs_pos.mpr hi) ((dvd_abs ..).mpr hd)).trans (coord _ i)

theorem small_pair (hu : primitive u) (hv : primitive v)
    (lu : line d a b u) (lv : line d a b v) (h : 2*sz u*sz v < (d:ℤ)) :
    u = v ∨ u = -v := by
  apply parallel_pair hu hv
  by_contra hn
  exact h.not_ge ((cross_lower lu lv hn).trans (cross_sz _ _))

theorem primitive_count {S : Finset Vec} (hd : 0 < d) (hR : 0 < R)
    (hp : ∀ x ∈ S, primitive x) (hl : ∀ x ∈ S, line d a b x)
    (hb : ∀ x ∈ S, sz x ≤ R) :
    S.card ≤ 2 ∨ (S.card:ℤ)*d ≤ 32*R^2 ∨ (S.card:ℤ)*(d:ℤ)^2 ≤ 384*R^3 := by
  classical
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  by_cases single : ∀ x ∈ S, cross x v = 0
  · left
    apply le_trans _ (Finset.card_le_two (a := v) (b := -v))
    apply Finset.card_le_card
    intro x hx
    simpa using parallel_pair (hp x hx) (hp v hv) (single x hx)
  push Not at single
  obtain ⟨w,hw,ne⟩ := single
  have lo : (0:ℤ) < 2*R := by omega
  let L := ((d:ℤ)-1)/(2*R) + 1
  have Ld : (d:ℤ) ≤ L*(2*R) := by
    have hi : ((d:ℤ)-1)/(2*R) < L := by dsimp [L]; omega
    have := (Int.ediv_lt_iff_lt_mul lo).mp hi
    omega
  have low (u : Vec) (lu : line d a b u) (nu : u ≠ 0) : L ≤ sz u := by
    obtain ⟨x,hx,neq⟩ : ∃ x ∈ S, cross x u ≠ 0 := by
      by_contra! hn
      exact ne (parallel_trans (hn w hw) (hn v hv) nu)
    have h := (cross_lower (hl x hx) lu neq).trans (cross_sz _ _)
    have h' := mul_le_mul_of_nonneg_right (hb x hx) (sz_nonneg u)
    have hh : (d:ℤ)-1 < sz u * (2*R) := by linarith
    have := Int.ediv_lt_of_lt_mul lo hh
    dsimp [L]
    omega
  have diff (x) (hx : x ∈ S) (y) (hy : y ∈ S) : line d a b (x-y) := by
    unfold line
    rw [tag_sub,hl x hx,hl y hy,sub_self]
  have detlow (x y z : Vec) (lx : line d a b x) (ly : line d a b y)
      (lz : line d a b z) (nz : det x y z ≠ 0) : (d:ℤ)^2 ≤ |det x y z| := by
    obtain ⟨i,rfl⟩ := line_basis lx
    obtain ⟨j,rfl⟩ := line_basis ly
    obtain ⟨k,rfl⟩ := line_basis lz
    exact Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr ⟨det i j k, basis_det ..⟩)
  rcases Seven.rank_bound hb diff low (fun _ _ hx hy => cross_lower hx hy)
      (by positivity) detlow with h|h|h|h
  · exact Or.inl (by omega)
  · right; left
    have t := mul_le_mul_of_nonneg_left Ld (Nat.cast_nonneg (α:=ℤ) S.card)
    have z := mul_le_mul_of_nonneg_right h lo.le
    nlinarith
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

#print axioms parallel_pair
#print axioms cross_lower
#print axioms small_pair
#print axioms primitive_count
end ThreeCubesResearch.FX.Quartic
