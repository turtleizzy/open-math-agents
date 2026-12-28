import Dec28SiftError

/-! A uniform gap bound for avoiding six arbitrary residues at every prime above seven. -/
namespace ThreeCubesResearch.IntervalSift

open Finset
open scoped Classical
variable {F : Forbidden} {s : Finset ℕ}

theorem lower (v : Valid F s) : (1/4:ℚ)^s.card ≤ weight F s := by
  rw [← prod_const]
  apply prod_le_prod (by intros; positivity)
  intro p hp
  obtain ⟨_,gt,le⟩ := v p hp
  have a : (8:ℚ)≤p := by exact_mod_cast (show 8≤p by omega)
  have b : ((F p).card:ℚ)≤6 := by exact_mod_cast le
  have c : ((F p).card:ℚ)/p≤3/4 := by
    rw [div_le_iff₀ (by linarith : (0:ℚ)<p)]
    linarith
  linarith

theorem hit (v : Valid F s) (a : ℤ) :
    ∃ x : ℤ, a≤x ∧ x≤a+28^s.card ∧ Safe F s x := by
  let b := a+28^s.card+1
  have lt : a<b := by unfold b;linarith [pow_pos (by decide : (0:ℤ)<28) s.card]
  have e := estimate lt.le v (by decide : (0:ℤ)<1) (fun p _ => (show IsCoprime (1:ℤ) (p:ℤ) from ⟨1,0,by ring⟩)) 0
  have p : (0:ℚ)<(b:ℚ)-a := sub_pos.mpr (by exact_mod_cast lt)
  have j : (7:ℚ)^s.card < ((b:ℚ)-a)*weight F s := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (lower v) p.le)
    unfold b
    push_cast
    rw [show ((a:ℚ)+28^s.card+1-a)=(28:ℚ)^s.card+1 by ring,add_mul,← mul_pow]
    norm_num
  rw [Int.cast_one,div_one,abs_le] at e
  have good : 0<(box F s a b 1 0).card := by
    have z : (0:ℚ)<(box F s a b 1 0).card := by linarith only [e.1,j]
    exact_mod_cast z
  obtain ⟨x,hx⟩ := card_pos.mp good
  obtain ⟨h,_,y⟩ := mem_filter.mp hx
  obtain ⟨l,u⟩ := mem_Ico.mp h
  exact ⟨x,l,by unfold b at u;omega,y⟩

#print axioms hit

end ThreeCubesResearch.IntervalSift
