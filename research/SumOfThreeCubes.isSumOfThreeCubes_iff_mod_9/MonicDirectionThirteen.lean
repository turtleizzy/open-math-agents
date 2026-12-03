import Mathlib

/-! A fixed Eisenstein residual field on the original monic line forces
13² | n as soon as 13 | n. The central variable marks the negative direction. -/
namespace ThreeCubesResearch.MonicDirectionThirteen

def F {S : Type*} [CommRing S] (x y z : S) : S := x^3+y^3+z^3
def Q {S : Type*} [CommRing S] (x y z : S) : S :=
  4*(x^2-y^2+z^2)-3*(x+y+z)^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem residue_table : ∀ x y z c : ZMod 13, F x y z=0 → Q x y z=c^2 →
    c=0 ∧ ((z=0 ∧ x+y=0) ∨ (x=0 ∧ z+y=0)) := by decide +kernel

private theorem branch (x y z c : ℤ) (hs : Q x y z=c^2)
    (hd : 13∣c) (hz : 13∣z) (hv : 13∣x+y) : 169∣F x y z := by
  obtain ⟨w, rfl⟩ := hz
  obtain ⟨d, rfl⟩ := hd
  obtain ⟨v, ev⟩ := hv
  have hy : y= -x+13*v := by omega
  subst y
  let g := -3*x*v^2+18*x*v*w-3*x*w^2+104*v^3+104*w^3
  have eight : 8 * F x (-x+13*v) (13*w) = 169*(3*x*d^2+g) := by
    dsimp [F,g]
    unfold Q at hs
    linear_combination 3*x*hs
  use F x (-x+13*v) (13*w)-21*(3*x*d^2+g)
  linear_combination -21*eight

theorem square_forces_square_divisor (x y z c : ℤ) (hn : 13∣F x y z)
    (hs : Q x y z=c^2) : 169∣F x y z := by
  have hf : F (x:ZMod 13) y z=0 := by
    simpa [F] using (ZMod.intCast_zmod_eq_zero_iff_dvd (F x y z) 13).mpr hn
  have hq : Q (x:ZMod 13) y z=(c:ZMod 13)^2 := by
    simpa [Q] using congrArg (fun t : ℤ => (t:ZMod 13)) hs
  obtain ⟨hc,hh⟩ := residue_table _ _ _ _ hf hq
  have cd : 13∣c := (ZMod.intCast_zmod_eq_zero_iff_dvd c 13).mp hc
  rcases hh with ⟨hz,ha⟩ | ⟨hx,ha⟩
  · exact branch x y z c hs cd ((ZMod.intCast_zmod_eq_zero_iff_dvd z 13).mp hz)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (x+y) 13).mp (by simpa using ha))
  · have hq' : Q z y x = c^2 := by
      unfold Q at hs ⊢
      linear_combination hs
    have v := branch z y x c hq' cd ((ZMod.intCast_zmod_eq_zero_iff_dvd x 13).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (z+y) 13).mp (by simpa using ha))
    simpa [F, add_comm, add_left_comm, add_assoc] using v

theorem represented_example :
    F (1:ℤ) 13 25=17823 ∧ 17823=3*13*(457:ℤ) ∧ ¬(169:ℤ)∣17823 := by
  norm_num [F]

#print axioms residue_table
#print axioms square_forces_square_divisor
#print axioms represented_example

end ThreeCubesResearch.MonicDirectionThirteen
