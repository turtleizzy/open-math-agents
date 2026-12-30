import Dec30QCBandRecurrence

/-! Removing the primitive part from the fifth-power identity saves two powers of the displacement. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def coeffs (A : Vec) := Block.coeff A 0*Block.coeff A 1*Block.coeff A 2

theorem divides_coeffs (A : Vec) (u : Fin 3) : Block.coeff A u ∣ coeffs A := by
  fin_cases u
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact dvd_mul_left _ _

theorem coeffs_ne (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (eq : cube A=n*D^3) :
    coeffs A ≠ 0 := by
  have nz : cube A ≠ 0 := by simpa [eq,eq_comm] using Rotor.nocube_scale nc dn 0
  have m (z : ℤ) : cube A-z^3 ≠ 0 := sub_ne_zero.mpr fun e =>
    Rotor.nocube_scale nc dn z (e.symm.trans eq)
  have b (i : Fin 3) : Block.coeff A i ≠ 0 := mul_ne_zero (mul_ne_zero nz (m _)) (m _)
  exact mul_ne_zero (mul_ne_zero (b _) (b _)) (b _)

theorem coefficients (a : Box 2 h A) : Fit 2 (27*h+24) (coeffs A) := by
  have b (i : Fin 3) : Fit 2 (9*h+8) (Block.coeff A i) :=
    ((a.cube.mul (a.cube.sub ((a _).pow 3))).mul (a.cube.sub ((a _).pow 3))).mono (by omega)
  exact (((b 0).mul (b 1)).mul (b 2)).mono (by omega)

theorem primitive_remove (e : dot R V=1) (a : polar V A=0)
    (b : (q:ℤ) ∣ x*polar A V) (c : (q:ℤ) ∣ x*cube V) :
    (q:ℤ) ∣ x*coeffs A := by
  obtain ⟨P,h⟩ := primitive_powers e 5
  have d : (q:ℤ) ∣ dot P ((x*coeffs A) • (fun i => V i^5 : Vec)) := by
    apply Seven.dot_dvd
    intro i
    exact (Block.coordinate (by rw [a,mul_zero];exact dvd_zero _) b c i).trans
      (mul_dvd_mul_right (mul_dvd_mul_left x (divides_coeffs A i)) _)
  rwa [MeshContact.dot_scale,h,mul_one] at d

#print axioms coefficients
#print axioms primitive_remove
end
end Rim

end ThreeCubesResearch.QC
