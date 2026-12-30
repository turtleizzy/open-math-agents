import Dec30NXBTable

/-! A further period preserves all residues and arranges a mixed sign. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

variable {w u v e x y : ℤ}

theorem Aligned.transport (p : Aligned u v e x y) {f g : ℤ}
    (i : x ≡ f [ZMOD 9]) (j : y ≡ g [ZMOD 9]) : Aligned u v e f g := by
  unfold Aligned A B C at *
  simp only [← Int.modEq_iff_dvd] at *
  exact ⟨p.1.trans ((i.pow 2).mul_left _),p.2.1.trans ((j.pow 2).mul_left _),
    p.2.2.trans ((i.mul_left _).mul j)⟩

theorem Pair.positive (p : Pair w u v e x y) (h : Aligned u v e x y) :
    ∃ f g : ℤ, Pair w u v e f g ∧ Aligned u v e f g ∧ 0<f*g := by
  rcases lt_trichotomy 0 (x*y) with a|a|a
  · exact ⟨_,_,p,h,a⟩
  · have l := h.2.2
    unfold C at l
    rw [mul_assoc,←a] at l
    norm_num at l
  refine ⟨_,_,p.act (s:=15990898437631) (t:=741560158368)
    (by decide) (by decide) (by decide),h.transport ?_ ?_,?_⟩
  · rw [Int.modEq_iff_dvd]
    unfold X
    ring_nf
    omega
  · rw [Int.modEq_iff_dvd]
    unfold Y
    ring_nf
    omega
  rcases p.par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    unfold X Y <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem Pair.mixed_sign (p : Pair w u v e x y) (a : 0<x*y) :
    A u e x*D e x y<0 := by
  have i : x≠0 := fun q => by simp [q] at a
  have j := mul_pos (sq_pos_of_ne_zero i) a
  unfold A D
  rcases p.par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> nlinarith

#print axioms Pair.positive
#print axioms Pair.mixed_sign
end Toric.Binary

end ThreeCubesResearch.NX
