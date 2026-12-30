import Dec30NXDuoLift

/-! Simultaneous local cube conditions on a degree twelve integral polynomial family. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree12

variable {n u s : ℤ}

theorem Frame.local_n (p : Frame n u s) (h : IsCoprime 3 n) :
    Local n (4*A n u) ∧ Local n (4*B n s) ∧ Local n (4*C n u s) := by
  obtain ⟨i,⟨k,hk⟩,j⟩ := p.residues
  have l : n ∣ -(4*B n s)-1 := ⟨-k,by linear_combination -hk⟩
  refine ⟨away i h,by simpa using (away l h).neg,?_⟩
  rw [show 4*C n u s=(12*n)^3*W n u s by unfold C;ring]
  exact (away j h).scale _

theorem Frame.at_nine (p : Frame n u s) (h : n%9=7) :
    9 ∣ -A n u-1 ∧ 9 ∣ -B n s-1 ∧ 9 ∣ 16*n^3*W n u s-1 := by
  have hx : n ≡ 7 [ZMOD 9] := h
  have t : T n ≡ 7 [ZMOD 9] :=
    ((hx.mul_left 6).add_left 1).trans (by decide)
  have v : V n ≡ 2 [ZMOD 9] :=
    ((hx.mul_left 4).add_left 1).trans (by decide)
  have r : R n ≡ 7 [ZMOD 9] := by
    unfold R
    exact (((((Int.ModEq.refl (n:=9) 1).sub (hx.mul_left 30)).add
      ((hx.pow 2).mul_left 216)).add ((hx.pow 3).mul_left 2016)).add
      ((hx.pow 4).mul_left 3456)).trans (by decide)
  have i : u ≡ 2 [ZMOD 9] := by
    have a := p.left
    unfold Int.ModEq; omega
  have j : s ≡ 1 [ZMOD 9] := by
    have q : 2*s ≡ 2 [ZMOD 9] := by
      rw [p.right]
      exact ((((hx.mul_left 15).add_left (-1)).add ((hx.pow 2).mul_left 96)).add
        ((hx.pow 3).mul_left 144)).trans (by decide)
    unfold Int.ModEq at q ⊢
    omega
  refine ⟨Int.modEq_iff_dvd.mp ?_,Int.modEq_iff_dvd.mp ?_,Int.modEq_iff_dvd.mp ?_⟩
  · unfold A
    exact (((((t.mul (i.pow 2)).mul v).mul (r.pow 2)).neg).trans (by decide)).symm
  · unfold B
    exact (((((t.pow 2).neg.mul (j.pow 2)).mul r).neg).trans (by decide)).symm
  unfold W
  exact ((((hx.pow 3).mul_left 16).mul (((i.mul_left (-4)).mul (v.pow 2)).mul j)).trans
    (by decide)).symm

theorem Frame.local_3 (p : Frame n u s) (h : n%9=7) :
    Local 3 (A n u) ∧ Local 3 (B n s) ∧ Local 3 (C n u s) := by
  obtain ⟨i,j,k⟩ := p.at_nine h
  refine ⟨by simpa using (three i).neg,by simpa using (three j).neg,?_⟩
  rw [show C n u s=3^3*(16*n^3*W n u s) by unfold C; ring]
  exact (three k).scale 3

#print axioms Frame.local_n
#print axioms Frame.local_3

end Toric.Degree12

end ThreeCubesResearch.NX
