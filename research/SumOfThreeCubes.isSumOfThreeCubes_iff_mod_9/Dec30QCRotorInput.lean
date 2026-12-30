import Dec30QCRotorGood

/-! Integer input for the two phases and evaluation of the modular congruence. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def Input (P : Base) (C : ℤ) (Y : ℕ) (w z : ℤ) : Prop :=
  ∀ v : V, ∃ L d : ℤ,
    (Y:ℤ)^4 ∣ w - P.prod v * L - (P.prod v:ℤ)^2*d*z ∧
    |L|^3 ≤ C * P.prod v * (Y:ℤ)^11 ∧
    |d|^3 * (P.prod v:ℤ)^2 ≤ C * (Y:ℤ)^2

theorem congr_ch [NeZero m] {w z L d : ℤ} (h : Free P m) (v : V)
    (hc : (m:ℤ) ∣ w - P.prod v * L - (P.prod v:ℤ)^2*d*z) :
    ch h w (-up v) - d • ch h z (up v) = ((↑L / m : ℝ) : T) := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hc
  push_cast at he
  have hh : (w : ZMod m) = P.prod v * (L:ZMod m) + (P.prod v:ZMod m)^2*d*z := by
    linear_combination he
  rw [ch, ch, ← map_zsmul, ← map_sub, ← ZMod.toAddCircle_intCast, zsmul_eq_mul]
  congr 1
  rw [hh,amp_up,amp_neg,← amp_up h v]
  let a := amp h (up v)
  change (↑(a⁻¹) : ZMod m) * (a * (L:ZMod m) + (a:ZMod m)^2*d*z) -
    d * ((a:ZMod m) * z) = L
  rw [show (a:ZMod m) * L + (a:ZMod m)^2*d*z =
    a * ((L:ZMod m)+d*((a:ZMod m)*z)) by ring, ← mul_assoc, Units.inv_mul,one_mul]
  abel

#print axioms congr_ch

end
end Rotor

end ThreeCubesResearch.QC
