import Dec30QCRotorRigid
import Dec29RootBarrierCommon
import Dec29FXMeshFamily

/-! Compatible rows and the second order congruence at any common rational center. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


def Plane (D : ℤ) (A Z : Vec) : ℤ := 3*polar (A-D • Z) A

omit ρ in
theorem see (f : Row n F) : MeshSharp.Family n 0 F :=
  ⟨f.precise,f.compatible,0,fun q _ i => by simp⟩

omit ρ in
theorem contact (f : Row n F) (hq : 0 < q) (e : cube A=n*D^3) (d : r ∣ q)
    (c : ∀ i, (r:ℤ) ∣ A i-D*F q i) : (r:ℤ)^2 ∣ Plane D A (F q) := by
  apply second_order (n:=n*D^3) (by simp [e])
  · rw [MeshSharp.cube_scale,mul_comm n,← mul_sub]
    exact dvd_mul_of_dvd_right ((see f).value_down hq d) _
  · intro i
    exact dvd_sub_comm.mp (c i)

theorem aligned (f : Row n F) (h : ∀ i, MeshSharp.AtPrime F (P.p i) D A)
    (hq : 0 < q) {v : V} (d : P.prod v ∣ q) (j : Fin 3) :
    (P.prod v:ℤ) ∣ A j-D*F q j := by
  apply P.prod_dvd_int
  intro i
  have di : P.p i ^ v i ∣ q :=
    (Finset.dvd_prod_of_mem (fun k => P.p k ^ v k) (Finset.mem_univ i)).trans d
  exact (h i).lift (see f) (P.prime i) (v i) hq di j

omit ρ in
theorem plane_diff (d : ∀ i, (r:ℤ) ∣ U i-Z i) (D : ℤ) (A : Vec) :
    (r:ℤ) ∣ Plane D A U-Plane D A Z := by
  rw [show Plane D A U-Plane D A Z = -3*D*(dot U (Grad A) - dot Z (Grad A))
    by simp [Plane,dot,polar,Grad]; ring]
  exact dvd_mul_of_dvd_right (MeshSharp.dot_change d _) _

omit ρ in
theorem plane_bound (D : ℤ) (A Z : Vec) :
    |Plane D A Z| ≤ 9*sz (Grad A)*sz (A-D • Z) := by
  change |3*dot (A-D • Z) (Grad A)| ≤ _
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
  exact (mul_le_mul_of_nonneg_left (Seven.dot_le _ _) (by decide : (0:ℤ) ≤ 3)).trans_eq
    (by ring)

#print axioms aligned
#print axioms contact
#print axioms plane_diff
#print axioms plane_bound

end
end Rotor

end ThreeCubesResearch.QC
