import Dec30QCPatchUpper
import Dec30QCPatchLower

/-! For every small divisor the proportion of selected indices it divides is at most forty times the uniform proportion. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

def multiples (S : Finset ℕ) (s : ℕ) := S.filter (s ∣ ·)

theorem split (h : i ∈ multiples (indices x Z) s) :
    i ∈ indices x Z ∧ s ∣ i := mem_filter.mp h

theorem plain (z : 1 ≤ Z) (s : ℕ) :
    (multiples (indices x Z) s).card*s ≤ Z^95 := by
  have h : (multiples (indices x Z) s).card ≤ (Icc 1 (Z^95/s)).card := by
    apply card_le_card_of_injOn (fun i => i/s)
    · intro i v
      obtain ⟨m,d⟩ := split v
      obtain ⟨l,u,_⟩ := mem m
      have b : 0 < i := (pow_pos z _).trans_le l
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd b d) (Nat.pos_of_dvd_of_pos d b),
        Nat.div_le_div_right u⟩
    · intro i a j b e
      exact (Nat.div_mul_cancel (split a).2).symm.trans
        ((congrArg (· * s) e).trans (Nat.div_mul_cancel (split b).2))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)

theorem frequency (z : 4 ≤ Z) (no : ¬Quick x Z) (ps : 0 < s) (ls : s ≤ Z^10) :
    (multiples (indices x Z) s).card*s ≤ 40*(indices x Z).card := by
  obtain ⟨k,c,m⟩ := mesh (by omega) no ps ls
  have pz : 0 < Z := by omega
  let S := multiples (indices x Z) s
  let T := S.image (fun i => i/s)
  have t : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => i/s) (fun _ v => mem_image_of_mem _ v)
    intro i a j b e
    exact (Nat.div_mul_cancel (split a).2).symm.trans
      ((congrArg (· * s) e).trans (Nat.div_mul_cancel (split b).2))
  have f (i : ℕ) (v : i ∈ T) : i ≤ Z^95/s ∧ Hit (s*x) Z i := by
    obtain ⟨j,h,rfl⟩ := mem_image.mp v
    obtain ⟨w,d⟩ := split h
    obtain ⟨_,b,u⟩ := mem w
    refine ⟨Nat.div_le_div_right b,?_⟩
    unfold Hit at *
    rw [← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel d]
    exact u
  have l : k ≤ Z^95/s := by
    rw [Nat.le_div_iff_mul_le ps]
    apply (Nat.mul_le_mul m.high ls).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right pz (by decide)
  have u := m.count (by omega) l (Nat.div_le_self _ _) T f
  apply le_of_mul_le_mul_right _ (pow_pos pz 6)
  calc
    S.card*s*Z^6 ≤ T.card*Z^6*s := by rw [mul_right_comm];gcongr
    _ ≤ 10*(Z^95/s)*s := Nat.mul_le_mul_right _ u
    _ ≤ 10*Z^95 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 10*Z^89*Z^6 := by ring
    _ ≤ _ := by
      rw [show 40*(indices x Z).card=10*(4*(indices x Z).card) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lower z no))

#print axioms plain
#print axioms frequency

end
end Patch

end ThreeCubesResearch.QC
