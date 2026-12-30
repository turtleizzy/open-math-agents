import Dec30QCTunnelMake
import Dec30QCTunnelCluster

/-! Any two exceptional primes would produce a forbidden grid. Hence three rational local limits suffice. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}

open RootBarrier FX.Mesh

theorem alone (f : Row n F) (s : Slow 1 3 F)
    (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (pr : Primes p q) :
    MeshSharp.AtPrime F p D A ∨ MeshSharp.AtPrime F q D A := by
  by_contra! bad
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
  have back {r : ℕ} (a : MeshSharp.AtPrime L r D R) : MeshSharp.AtPrime F r D A := by
    intro k j
    simpa only [L,R,RootBarrier.turn,add_sub_cancel] using a k (j-i)
  obtain ⟨B,pb,w⟩ := keys g pr nc dn ((turn_cube i A).trans e) (by simpa [turn] using hi)
    (fun a => bad.1 (back a)) (fun a => bad.2 (back a))
  exact conflict g t c (free_at cp pr.left bad.1) (free_at cp pr.right bad.2) pr pb w

theorem center (f : Row n F) (s : Slow 1 3 F)
    (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) :
    ∃ Z : Vec, A=D • Z ∧ cube Z=n ∧ Joint F 1 Z := by
  exact cluster f s (fun pr => alone f s cp nc dn pr) nc dn

theorem three (f : Row n F) (s : Slow 1 3 F) (nc : ∀ z : ℤ, z^3 ≠ n)
    (cp : ∀ j, RationalAt F (P.p j)) :
    ∃ Z : Vec, cube Z=n ∧ Joint F 1 Z := by
  obtain ⟨D,A,dn,h⟩ := cp 0
  obtain ⟨Z,_,e,a⟩ := Tunnel.center f s (P:=P)
    (fun j => unify f s nc (P.prime 0) (P.prime j) dn h (cp j)) nc dn
  exact ⟨Z,e,a⟩

#print axioms alone
#print axioms center
#print axioms three

end
end Tunnel

end ThreeCubesResearch.QC
