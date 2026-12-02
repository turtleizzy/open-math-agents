import SquarefreeCubicSieveBounds

/-! Small and large prime-square bounds in an arbitrary rectangular box.
The spacing bound on primitive slopes costs one extra point per root. -/
namespace ThreeCubesResearch.SquarefreeCubicRectangles

open Finset SquarefreeCubicGrid SquarefreeCubicSpacing PrimeDenominatorForms
open SquarefreeCubicSieveBounds (Slopes)

def badAt (a b c d : ℤ) (M A B U V p : ℕ) : Finset (ℕ × ℕ) :=
  (rectGrid U V).filter fun ij =>
    let uv := rectPoint M A B U V ij
    (p ∣ uv.1 ∧ p ∣ uv.2) ∨
      (uv.1.Coprime uv.2 ∧ (p : ℤ) ^ 2 ∣ form a b c d uv.1 uv.2)

theorem mem_badAt {a b c d : ℤ} {M A B U V p : ℕ} {ij : ℕ × ℕ} :
    ij ∈ badAt a b c d M A B U V p ↔ ij ∈ rectGrid U V ∧
      ((p ∣ coord M A U ij.1 ∧ p ∣ coord M B V ij.2) ∨
        ((coord M A U ij.1).Coprime (coord M B V ij.2) ∧
          (p : ℤ) ^ 2 ∣ form a b c d (coord M A U ij.1) (coord M B V ij.2))) :=
  mem_filter

theorem small {a b c d : ℤ} {M A B U V p : ℕ} (hp : p.Prime)
    (hdu : p ^ 2 ∣ U) (hdv : p ^ 2 ∣ V) (hm : ¬p ∣ M)
    {S : Finset (ZMod (p ^ 2))} (hs : S.card ≤ 3) (roots : Slopes a b c d p S) :
    (badAt a b c d M A B U V p).card ≤ 4 * ((U * V) / p ^ 2) := by
  classical
  let common := (rectGrid U V).filter fun ij => p ∣ coord M A U ij.1 ∧ p ∣ coord M B V ij.2
  let fiber (r : ZMod (p ^ 2)) := (rectGrid U V).filter fun ij =>
    (coord M A U ij.1 : ZMod (p ^ 2)) = r * (coord M B V ij.2 : ZMod (p ^ 2))
  have sub : badAt a b c d M A B U V p ⊆ common ∪ S.biUnion fiber := by
    intro ij hij
    obtain ⟨hij, co | ⟨cop, dv⟩⟩ := mem_filter.mp hij
    · exact mem_union_left _ (mem_filter.mpr ⟨hij, co⟩)
    · obtain ⟨r, hr, e⟩ := roots _ _ cop dv
      exact mem_union_right _ (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hij, e⟩⟩)
  have cop := (hp.coprime_iff_not_dvd.mpr hm).symm
  have cm := rect_common_small M A B U V p hp.pos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdu)
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdv)
    ((ZMod.isUnit_iff_coprime ..).mpr cop)
  have cc := Finset.card_biUnion_le_card_mul S fiber ((U * V) / p ^ 2) fun r _ =>
    rect_root_small M A B U V (p ^ 2) (pow_pos hp.pos _) hdu
      ((ZMod.isUnit_iff_coprime ..).mpr (cop.pow_right 2)) r
  exact (card_le_card sub).trans <| (card_union_le _ _).trans <| calc
    _ ≤ (U * V) / p ^ 2 + 3 * ((U * V) / p ^ 2) :=
      Nat.add_le_add cm (cc.trans (Nat.mul_le_mul_right _ hs))
    _ = _ := by omega

theorem large {a b c d : ℤ} {M A B U V p : ℕ} (hp : p.Prime)
    (ha : A < M) (hb : B < M) (hu : 0 < U) (hv : 0 < V)
    {S : Finset (ZMod (p ^ 2))} (hs : S.card ≤ 3) (roots : Slopes a b c d p S) :
    (badAt a b c d M A B U V p).card ≤ 3 + 4 * (8 * (M * U) * (M * V) / p ^ 2) := by
  classical
  let X := M * U
  let Y := M * V
  have hm := Nat.zero_lt_of_lt ha
  have hx : 0 < X := Nat.mul_pos hm hu
  have hy : 0 < Y := Nat.mul_pos hm hv
  let common := (rectangle X Y).filter fun ij => p ∣ ij.1 ∧ p ∣ ij.2
  let fiber (r : ZMod (p ^ 2)) := (rectangle X Y).filter fun ij =>
    ij.1.Coprime ij.2 ∧ (ij.1 : ZMod (p ^ 2)) = r * (ij.2 : ZMod (p ^ 2))
  have ct : (badAt a b c d M A B U V p).card ≤ (common ∪ S.biUnion fiber).card := by
    apply card_le_card_of_injOn (rectPoint M A B U V) _ (rect_injective hm A B U V).injOn
    intro ij hij
    obtain ⟨hij, co | ⟨cop, dv⟩⟩ := mem_filter.mp hij
    · exact mem_union_left _ (mem_filter.mpr ⟨rect_mem_box ha hb hij, co⟩)
    · obtain ⟨r, hr, e⟩ := roots _ _ cop dv
      exact mem_union_right _ (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨rect_mem_box ha hb hij, cop, e⟩⟩)
  have cm : common.card ≤ 8 * X * Y / p ^ 2 :=
    (rect_common_large X Y p hx hy hp.pos).trans (Nat.div_le_div_right (Nat.mul_le_mul_right Y (Nat.mul_le_mul_right X (by decide : 4≤8))))
  have cc := Finset.card_biUnion_le_card_mul S fiber (8 * X * Y / p ^ 2 + 1) fun r _ =>
    count_rectangle X Y (p ^ 2) hy (pow_pos hp.pos _) r
  exact ct.trans <| (card_union_le _ _).trans <| calc
    _ ≤ 8 * X * Y / p ^ 2 + 3 * (8 * X * Y / p ^ 2 + 1) :=
      Nat.add_le_add cm (cc.trans (Nat.mul_le_mul_right _ hs))
    _ = _ := by dsimp [X,Y]; omega

#print axioms small
#print axioms large
end ThreeCubesResearch.SquarefreeCubicRectangles
