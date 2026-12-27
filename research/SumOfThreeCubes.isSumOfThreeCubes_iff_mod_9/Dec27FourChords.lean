import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Four affine lines on the sum / difference chart of x³ + y³ = D.
The hypotheses only use incidences. Five different abscissae suffice.
-/

noncomputable section
namespace ThreeCubesResearch.FourChords
open Polynomial

structure Line where
  m : ℚ
  b : ℚ

def Line.atSum (a : Line) (t : ℚ) := a.m*t+a.b
def Line.poly (a : Line) : ℚ[X] := C a.m*X+C a.b

def triples {R : Type*} [CommRing R] (a b c d : R) :=
  a*b*c+a*b*d+a*c*d+b*c*d

def test (D t a b c d : ℚ) :=
  3*t*triples a b c d+(4*D-t^3)*(a+b+c+d)

def meet (D t a b : ℚ) : Prop := a+b=0 ∧ t^3+3*t*a^2=4*D

def Incidence (D t a b c d : ℚ) : Prop :=
  meet D t a b ∨ meet D t a c ∨ meet D t a d ∨
  meet D t b c ∨ meet D t b d ∨ meet D t c d

theorem test_eq_zero {D t a b c d : ℚ} (h : Incidence D t a b c d) :
    test D t a b c d=0 := by
  unfold test triples
  rcases h with h|h|h|h|h|h <;> obtain ⟨e,f⟩ := h <;>
    rw [←f] <;> rw [eq_neg_of_add_eq_zero_left e] <;> ring

def relation (D : ℚ) (a b c d : Line) : ℚ[X] :=
  3*X*triples a.poly b.poly c.poly d.poly+
    (C (4*D)-X^3)*(a.poly+b.poly+c.poly+d.poly)

theorem evaluate (D t : ℚ) (a b c d : Line) :
    (relation D a b c d).eval t=
    test D t (a.atSum t) (b.atSum t) (c.atSum t) (d.atSum t) := by
  simp [relation,test,triples,Line.atSum,Line.poly]

def Five (D : ℚ) (a b c d : Line) : Prop :=
  ∃ S : Finset ℚ, 5 ≤ S.card ∧ ∀ t ∈ S,
    Incidence D t (a.atSum t) (b.atSum t) (c.atSum t) (d.atSum t)

variable {D : ℚ} {a b c d : Line}

theorem Five.interpolation (h : Five D a b c d) : relation D a b c d=0 := by
  obtain ⟨S,hs,he⟩ := h
  let p := relation D a b c d
  have hd : p.natDegree ≤ 4 := by
    dsimp [p,relation,triples,Line.poly]
    compute_degree
  by_contra hn
  have sub : S ⊆ p.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset,mem_roots hn]
    exact (evaluate D t a b c d).trans (test_eq_zero (he t ht))
  have le := (Finset.card_le_card sub).trans
    (p.roots.toFinset_card_le.trans ((Polynomial.card_roots' p).trans hd))
  exact (by decide : ¬ (5:ℕ)≤4) (hs.trans le)

def scale (a b c d : Line) : ℚ := -(a.m+b.m+c.m+d.m)/2

theorem Five.constant (h : Five D a b c d) (hD : D ≠ 0) :
    a.b+b.b+c.b+d.b=0 := by
  have e := evaluate D 0 a b c d
  rw [h.interpolation] at e
  simpa [test,Line.atSum,hD] using e.symm

theorem Five.first (h : Five D a b c d) (hD : D ≠ 0) (t : ℚ) :
    a.atSum t+b.atSum t+c.atSum t+d.atSum t = -2*scale a b c d*t := by
  unfold Line.atSum scale
  linear_combination h.constant hD

theorem Five.third (h : Five D a b c d) (hD : D ≠ 0) (t : ℚ) :
    3*triples (a.atSum t) (b.atSum t) (c.atSum t) (d.atSum t) =
      2*scale a b c d*(4*D-t^3) := by
  let v := scale a b c d
  have q : a.poly+b.poly+c.poly+d.poly = -(2*C v)*X := by
    have e : (C a.b+C b.b+C c.b+C d.b : ℚ[X])=0 := by
      rw [←map_add,←map_add,←map_add,h.constant hD,map_zero]
    have f : (C a.m+C b.m+C c.m+C d.m : ℚ[X])= -(2*C v) := by
      have e' : a.m+b.m+c.m+d.m= -(2*v) := by unfold v scale;ring
      rw [←map_add,←map_add,←map_add,e',map_neg,map_mul,map_ofNat]
    unfold Line.poly
    linear_combination e + X*f
  have e := h.interpolation
  unfold relation at e
  rw [q] at e
  have g : 3*triples a.poly b.poly c.poly d.poly=2*C v*(C (4*D)-X^3) := by
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    linear_combination e
  simpa [triples,Line.poly,Line.atSum,v] using congrArg (eval t) g

#print axioms Five.third
end ThreeCubesResearch.FourChords
