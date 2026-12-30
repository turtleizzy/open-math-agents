import Dec30NXFData

/-! All three entries coincide modulo nine and match cube residues away from three. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree42

variable {w f g : ℤ}

theorem cube_one (hw : w%3=1) : w^3 ≡ 1 [ZMOD 9] := by
  let t := w/3
  have h : w=1+3*t := by unfold t; omega
  apply Int.ModEq.symm
  exact Int.modEq_iff_dvd.mpr ⟨t+3*t^2+3*t^3,by rw [h];ring⟩

theorem Data.at_nine (h : Data w f g) :
    9 ∣ A w f-w ∧ 9 ∣ B g-w ∧ 9 ∣ C w f g-w := by
  let t := w/3
  have hw := h.hw
  have e : w=1+3*t := by unfold t; omega
  have v : w ≡ V w [ZMOD 9] :=
    Int.modEq_iff_dvd.mpr ⟨t^2,by unfold V; rw [e];ring⟩
  have j : 1 ≡ f [ZMOD 9] := Int.modEq_iff_dvd.mpr h.r
  have i : w-2 ≡ g [ZMOD 9] := Int.modEq_iff_dvd.mpr (by have := h.s;omega)
  have a : 9 ∣ A w f-w := by
    have k := (cube_one hw).symm.mul (v.mul (j.pow 2))
    exact Int.modEq_iff_dvd.mp (by simpa [A] using k)
  have b : 9 ∣ B g-w := by
    have k : w ≡ (w-2)^2 [ZMOD 9] :=
      Int.modEq_iff_dvd.mpr ⟨t^2-t,by rw [e];ring⟩
    exact Int.modEq_iff_dvd.mp (k.trans (i.pow _))
  exact ⟨a,b,by have := h.row.level;omega⟩

theorem Data.tame (h : Data w f g) :
    w ∣ V w*f^2-9^3 ∧ w ∣ B g-9^3 ∧ w ∣ -C w f g-9^3 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h.at_w
  have a : w ∣ V w*f^2-9^3 :=
    ⟨(w-1)*f^2+x*(f-27),by unfold V;linear_combination (f-27)*hx⟩
  have b : w ∣ B g-9^3 := ⟨y*(g-27),by unfold B;linear_combination (g-27)*hy⟩
  have c : w ∣ A w f := ⟨w^2*(V w*f^2),by unfold A;ring⟩
  refine ⟨a,b,?_⟩
  rw [show -C w f g-9^3=A w f+(B g-9^3)-3*w by linear_combination -h.row.level]
  exact dvd_sub (dvd_add c b) (dvd_mul_left _ _)

#print axioms Data.at_nine
#print axioms Data.tame
end Toric.Degree42

end ThreeCubesResearch.NX
