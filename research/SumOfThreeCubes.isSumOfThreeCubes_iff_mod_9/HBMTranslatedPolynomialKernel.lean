import HBMTranslatedIndexedEnergy
import Mathlib.Algebra.MvPolynomial.Eval

/-! The divisibility of all transformed minors and every auxiliary cleared
polynomial congruence is a single bounded kernel on the complete residue
grid. No independence or coprimality among the congruence moduli is needed. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPolynomialKernel
open Finset Matrix MvPolynomial HBMTranslatedGridParseval HBMTranslatedIndexedEnergy
  HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox HBMTranslatedLatticeChart HBMTranslatedSmallCRT
open scoped Matrix Classical

abbrev Poly := MvPolynomial (Fin 3 ⊕ Fin 3) ℤ
def ev (P : Poly) (x y : Vec) := MvPolynomial.eval (Sum.elim x y) P

theorem eval_local {Q n : ℕ} (dn : n∣Q) (P : Poly) (x y u v : Vec)
    (xeq : residue Q x=residue Q u) (yeq : residue Q y=residue Q v) (b : ℤ) :
    (n:ℤ)∣ev P x y-b ↔ (n:ℤ)∣ev P u v-b := by
  have vars : Int.castRingHom (ZMod Q) ∘ Sum.elim x y=Int.castRingHom (ZMod Q) ∘ Sum.elim u v := by
    funext i;cases i with
    | inl j => exact congrFun xeq j
    | inr j => exact congrFun yeq j
  have val : (ev P x y:ZMod Q)=(ev P u v:ZMod Q) := by
    change Int.castRingHom (ZMod Q) (MvPolynomial.eval (Sum.elim x y) P)=Int.castRingHom (ZMod Q) (MvPolynomial.eval (Sum.elim u v) P)
    rw [map_eval,map_eval,vars]
  have small : (ev P x y:ZMod n)=(ev P u v:ZMod n) := by
    simpa only [map_intCast] using congrArg (ZMod.castHom dn (ZMod n)) val
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_sub,small]

def row (A : Mat) (i : Fin 3) (f : Fin 3→Fin 3⊕Fin 3) : Poly :=
  ∑ j,MvPolynomial.C (A i j)*MvPolynomial.X (f j)

def minorP (A : Mat) (i j : Fin 3) : Poly :=
  row A i Sum.inl*row A j Sum.inr-row A j Sum.inl*row A i Sum.inr

theorem eval_minor (A : Mat) (i j : Fin 3) (x y : Vec) :
    ev (minorP A i j) x y=(A *ᵥ x) i*(A *ᵥ y) j-(A *ᵥ x) j*(A *ᵥ y) i := by
  simp [ev,minorP,row,mulVec,dotProduct]

variable {ι : Type*}
def good (A : Mat) (n : ℕ) (P : ι→Poly) (level : ι→ℕ) (val : ι→ℤ) (x y : Vec) :=
  minors n (A *ᵥ x) (A *ᵥ y) ∧ ∀ i,(level i:ℤ)∣ev (P i) x y-val i

theorem periodic {Q n : ℕ} (dn : n∣Q) (A : Mat) (P : ι→Poly) (level : ι→ℕ) (val : ι→ℤ)
    (levels : ∀ i,level i∣Q) (x y u v : Vec) (eqx : residue Q x=residue Q u) (eqy : residue Q y=residue Q v) :
    good A n P level val x y ↔ good A n P level val u v := by
  have same (i j) := eval_local dn (minorP A i j) x y u v eqx eqy 0
  simp only [eval_minor,sub_zero] at same
  exact and_congr (forall_congr' fun i => forall_congr' fun j => same i j)
    (forall_congr' fun i => eval_local (levels i) (P i) x y u v eqx eqy (val i))

def repr {Q : ℕ} (r : Grid Q 3) : Vec := fun i => (r i).val

def kernel {Q : ℕ} (A : Mat) (n : ℕ) (P : ι→Poly) (level : ι→ℕ) (val : ι→ℤ)
    (r s : Grid Q 3) : ℂ := if good A n P level val (repr r) (repr s) then 1 else 0

theorem at_rows {Q n : ℕ} [NeZero Q] (dn : n∣Q) (A : Mat) (P : ι→Poly) (level : ι→ℕ) (val : ι→ℤ)
    (levels : ∀ i,level i∣Q) (x y : Vec) :
    kernel A n P level val (residue Q x) (residue Q y)=(if good A n P level val x y then 1 else 0) := by
  have eq (r : Grid Q 3) : residue Q (repr r)=r := by ext i;simp [residue,repr]
  unfold kernel
  simp only [periodic dn A P level val levels _ _ x y (eq _) (eq _)]

#print axioms eval_local
#print axioms periodic
#print axioms at_rows
end ThreeCubesResearch.HBMTranslatedPolynomialKernel
