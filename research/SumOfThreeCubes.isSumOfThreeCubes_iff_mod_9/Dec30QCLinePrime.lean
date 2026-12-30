import Dec30QCLineSplit

/-! A direction for every prime outside six exceptions. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {p : ℕ} [Fact p.Prime]

theorem inert_cube (h : p%3=2) (z : ZMod p) (hz : z ≠ 0) :
    ∃ d : ZMod p, d≠0 ∧ z=d^3 := by
  refine ⟨z^((2*p-1)/3),pow_ne_zero _ hz,?_⟩
  rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one hz]
  ring

theorem inert_ram (hp : 5≤p) (h : p%3=2) (u : Bool) :
    ∃ a b M : ZMod p, Ram u a b M := by
  have h₂ : (2 : ZMod p)≠0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e))
  have h₃ : (3 : ZMod p)≠0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e))
  have h₉ : (9 : ZMod p)≠0 := by rw [show (9:ZMod p)=3^2 by ring]; exact pow_ne_zero _ h₃
  cases u
  · obtain ⟨d,hd,he⟩ := inert_cube h _ (mul_ne_zero h₂ (pow_ne_zero 3 h₃))
    refine ⟨2,1,ram false _ _ _ hd ?_ ?_ ?_⟩
    · convert h₃ using 1; unfold size; ring
    · convert mul_ne_zero (neg_ne_zero.mpr h₉) h₉ using 1
      simp only [real,imag,im,re,Bool.false_eq_true,if_false]
      ring
    · rw [←he]
      simp only [imag,im,Bool.false_eq_true,if_false]
      ring
  · obtain ⟨d,hd,he⟩ := inert_cube h _ (neg_ne_zero.mpr h₉)
    refine ⟨1,0,ram true _ _ _ hd ?_ ?_ ?_⟩
    · simp [size]
    · convert neg_ne_zero.mpr h₂ using 1
      simp only [real,imag,im,re,if_true]
      ring
    · rw [←he]
      simp only [imag,re,if_true]
      ring

def special (p : ℕ) := p=2 ∨ p=3 ∨ p=7 ∨ p=13 ∨ p=19 ∨ p=37

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

private theorem ram31 (u : Bool) : ∃ a b M : ZMod 31, Ram u a b M := by
  cases u
  · exact ⟨1,2,17,by constructor <;> decide⟩
  · exact ⟨1,4,11,by constructor <;> decide⟩

theorem good_ram (hs : ¬ special p) (u : Bool) : ∃ a b M : ZMod p, Ram u a b M := by
  have hp : p.Prime := Fact.out
  have hp₁ := hp.one_lt
  unfold special at hs
  by_cases h : 43 ≤ p
  · have hn : ¬ 3∣p := fun e => hs (Or.inr (Or.inl (hp.eq_one_or_self_of_dvd 3 e |>.resolve_left (by decide)).symm))
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    by_cases h₁ : p%3=1
    · exact split_ram h h₁ u
    · exact inert_ram (by omega) (by omega) u
  have h₄ : p≠4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have h₅ : 5≤p := by omega
  by_cases e : p%3=2
  · exact inert_ram h₅ e u
  have h₃₁ : p=31 := by
    interval_cases p <;> first | omega | exact False.elim (absurd hp (by decide))
  subst p
  exact ram31 u

#print axioms inert_ram
#print axioms good_ram

end Line

end ThreeCubesResearch.QC
