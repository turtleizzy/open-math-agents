import Dec30QCRotorTwo

/-! Rational limits at the six primes may be chosen independently. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
attribute [local instance] sixSize
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


def RationalAt (F : ℕ → Vec) (p : ℕ) : Prop :=
  ∃ (D : ℤ) (A : Vec), D ≠ 0 ∧ MeshSharp.AtPrime F p D A

theorem unify (f : Row n F) (s : Slow 1 3 F) (nc : ∀ z : ℤ, z^3 ≠ n)
    (hp : p.Prime) (hq : q.Prime)
    (dn : D ≠ 0) (cp : MeshSharp.AtPrime F p D A) (rq : RationalAt F q) :
    MeshSharp.AtPrime F q D A := by
  obtain ⟨E,R,en,cq⟩ := rq
  have e := two_tangent nc dn en (MeshSharp.cube_of_anchor cp (see f) hp)
    (MeshSharp.cube_of_anchor cq (see f) hq)
    (one_tangent f s hp hq cp cq) (one_tangent f s hq hp cq cp)
  apply MeshSharp.AtPrime.cancel (d:=E) _ (see f) hq en
  intro k i
  rw [e,Pi.smul_apply,smul_eq_mul,mul_comm E D,mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (cq k i) _

theorem six (f : Row n F) (s : Slow 1 3 F) (nc : ∀ z : ℤ, z^3 ≠ n)
    (cp : ∀ j, RationalAt F (P.p j)) :
    ∃ Z : Vec, cube Z=n ∧ Joint F 1 Z := by
  obtain ⟨D,A,dn,h⟩ := cp 0
  obtain ⟨Z,_,e,a⟩ := center f s (P:=P)
    (fun j => unify f s nc (P.prime 0) (P.prime j) dn h (cp j)) nc dn
  exact ⟨Z,e,a⟩

#print axioms unify
#print axioms six

end
end Rotor

end ThreeCubesResearch.QC
