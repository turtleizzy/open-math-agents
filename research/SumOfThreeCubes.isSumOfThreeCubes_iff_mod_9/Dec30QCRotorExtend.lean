import Dec30QCRotorSpread

/-! Removing the coordinate choice and extending rational agreement to all positive moduli. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
attribute [local instance] sixSize
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


theorem nocube_scale (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (z : ℤ) :
    z^3 ≠ n*D^3 := by
  intro e
  have m : D^3 ∣ z^3 := by rw [e]; exact dvd_mul_left _ _
  obtain ⟨b,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp m
  apply nc b
  apply mul_left_cancel₀ (pow_ne_zero 3 dn)
  linear_combination e

theorem factor_ne (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (e : cube A=n*D^3)
    (u : A 0 ≠ 0) (i : Fin 3) : factor A i ≠ 0 := by
  have nz : cube A ≠ 0 := by simpa [e,eq_comm] using nocube_scale nc dn 0
  have ne (z : ℤ) : cube A-z^3 ≠ 0 :=
    sub_ne_zero.mpr (fun h => nocube_scale nc dn z (h.symm.trans e))
  exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ u))
    (mul_ne_zero (mul_ne_zero nz (ne _)) (ne _))

theorem extend (f : Row n F) (s : Slow 1 3 F) (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (hp : p.Prime) : MeshSharp.AtPrime F p D A := by
  have e := MeshSharp.cube_of_anchor (cp 0) (see f) (P.prime 0)
  obtain ⟨i,hi⟩ := Stride.exists_coord (show A ≠ 0 by
    intro hz
    exact nocube_scale nc dn 0 (by simpa [hz,cube] using e))
  let L := fun q => RootBarrier.turn i (F q)
  have g : Row n L := by
    refine ⟨fun q r u v d j => f.compatible q r u v d (i+j),?_⟩
    intro q hq
    simpa only [L,turn_cube] using f.precise q hq
  obtain ⟨K,N,h⟩ := s
  have t : Slow 1 3 L :=
    ⟨K,N,fun q hq => (pow_le_pow_left₀ (sz_nonneg _) (turn_le i (F q)) 3).trans (h q hq)⟩
  let R := RootBarrier.turn i A
  have c : ∀ j, MeshSharp.AtPrime L (P.p j) D R := fun j k r => cp j k (i+r)
  have nz := factor_ne nc dn ((turn_cube i A).trans e) (by simpa [turn] using hi)
  have all := spread g t c nz hp
  intro k j
  simpa only [L,R,RootBarrier.turn,add_sub_cancel] using all k (j-i)

def Joint (F : ℕ → Vec) (D : ℤ) (A : Vec) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ i, (q:ℤ) ∣ A i-D*F q i

theorem joint (f : Row n F) (s : Slow 1 3 F) (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) : Joint F D A := by
  intro q hq i
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp d
  rw [← Int.natCast_dvd,Nat.cast_pow]
  exact (extend f s cp nc dn hp).lift (see f) hp k hq d i

#print axioms extend
#print axioms joint

end
end Rotor

end ThreeCubesResearch.QC
