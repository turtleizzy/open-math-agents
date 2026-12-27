import Dec27EqDirection
import Mathlib.Tactic.Tauto

/-! Making the common test a multiple of nine in the square-part construction forces a cube class. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

private theorem cancel_pair {v w : ℤ} (h : 3∣v+w) : 9∣v^3+w^3 := by
  obtain ⟨k,hk⟩ := h
  rw [show v=3*k-w by omega]
  exact ⟨3*k^3-3*k^2*w+k*w^2,by ring⟩

private theorem little {B X : ℤ} (h : 3∣2*B^2*X) : 3∣B ∨ 3∣X := by
  rcases Int.prime_three.dvd_or_dvd h with d|d
  · exact Or.inl (Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_or_dvd d).resolve_left (by decide)))
  exact Or.inr d

theorem obstruction (B A x r s e p q : ℤ) (a u : ℚ) (h : form r s=A*e)
    (hc : IsCoprime p q) (ho : offset_eq p q r s u) (he : 9∣e)
    (hm : (mid B A r s e:ℚ)-proj B A x r s e=6*cut B A r s a u ∨
          (mid B A r s e:ℚ)+proj B A x r s e=6*cut B A r s a u) :
    ∃ t : ℤ, 9∣(coord B A x r s e).det-t^3 := by
  obtain ⟨⟨R,rfl⟩,⟨S,rfl⟩⟩ := form_nine h he
  obtain ⟨E,rfl⟩ := he
  obtain ⟨v,w,hw,hu⟩ := offset_local hc ho
  have z := residue B A x R S E
  have d : 3∣B ∨ 3∣x+A ∨ 3∣B-x+A := by
    rcases hm with m|m
    · have := little (plus hw hu m)
      tauto
    · have := little (minus hw hu m)
      tauto
  rcases d with d|d|d
  · have := cancel_pair (v:=x) (w:=B-x) (by omega)
    exact ⟨-A-B,by omega⟩
  · have := cancel_pair (v:=B-x) (w:=-A-B) (by omega)
    exact ⟨x,by omega⟩
  · have := cancel_pair (v:=x) (w:=-A-B) (by omega)
    exact ⟨B-x,by omega⟩

#print axioms obstruction

end ThreeCubesResearch.EqualTests
