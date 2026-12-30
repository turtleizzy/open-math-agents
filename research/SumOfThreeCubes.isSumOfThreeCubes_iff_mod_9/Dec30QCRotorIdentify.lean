import Dec30QCRotorExtend

/-! The common rational point is integral and gives the compatible residues at every modulus. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
attribute [local instance] sixSize
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


theorem Joint.divide (h : Joint F D A) (f : Row n F) (dn : D ≠ 0) :
    ∃ Z : Vec, A = D • Z ∧ Joint F 1 Z := by
  have pd := Int.natAbs_pos.mpr dn
  have dv (i : Fin 3) : D ∣ A i := by
    have d := h _ pd i
    rw [Int.natCast_natAbs,abs_dvd] at d
    exact (dvd_sub_left (dvd_mul_right D _)).mp d
  choose Z hz using dv
  refine ⟨Z,funext hz,?_⟩
  intro q hq i
  have d := h _ (Nat.mul_pos pd hq) i
  rw [Nat.cast_mul,Int.natCast_natAbs,hz,← mul_sub] at d
  have e : (D*q:ℤ) ∣ D*(Z i-F (D.natAbs*q) i) := by
    rw [← abs_dvd,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact d
  have t := (mul_dvd_mul_iff_left dn).mp e
  rw [one_mul]
  simpa only [sub_add_sub_cancel] using dvd_add t (f.compatible _ _ hq
    (Nat.mul_pos pd hq) (dvd_mul_left _ _) i)

theorem center (f : Row n F) (s : Slow 1 3 F) (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) :
    ∃ Z : Vec, A = D • Z ∧ cube Z=n ∧ Joint F 1 Z := by
  obtain ⟨Z,e,h⟩ := (joint f s cp nc dn).divide f dn
  refine ⟨Z,e,?_,h⟩
  have l := MeshSharp.cube_of_anchor (cp 0) (see f) (P.prime 0)
  rw [e,MeshSharp.cube_scale,mul_comm n] at l
  exact mul_left_cancel₀ (pow_ne_zero 3 dn) l

#print axioms Joint.divide
#print axioms center

end
end Rotor

end ThreeCubesResearch.QC
