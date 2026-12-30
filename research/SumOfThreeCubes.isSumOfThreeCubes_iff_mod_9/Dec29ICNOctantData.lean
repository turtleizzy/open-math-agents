import Mathlib

/-! A locally finite parity calculation on possibly infinite label types.
The sets of incident faces below only need to include faces which can
contribute at the indicated vertex or edge. -/
namespace ThreeCubesResearch.ICN.Octant

open Finset
abbrev K := ZMod 2

structure Data (I V E T : Type) where
  root : V
  up : E → V → K
  down : T → E → K
  ends : E → Finset V
  stars : V → Finset E
  tops : E → Finset T
  a : I → E → K
  b : I → I → T → K
  pv : V → I
  pe : E → I
  ref : T → I
  tangent : E → Prop
  leaf : E → V
  exc : Finset E

namespace Data

variable {I V E T : Type} [DecidableEq V] [DecidableEq T]
  (D : Data I V E T)

def h (i : I) (t : T) := D.b i (D.ref t) t
def boundary (y : T → K) (e : E) := ∑ t ∈ D.tops e, D.down t e * y t
def corrected (i : I) (e : E) := D.a i e + D.boundary (D.h i) e
def C (e : E) := D.corrected (D.pe e) e

/-- Local hypotheses. The equation on a triangle expresses zero boundary
of its boundary at a vertex where the triangle is used. -/
structure Rules : Prop where
  end_mem : ∀ e v, D.up e v ≠ 0 → v ∈ D.ends e
  aug : ∀ e, ∑ v ∈ D.ends e, D.up e v = 0
  cocycle : ∀ i j k t, D.b i j t + D.b j k t = D.b i k t
  pair : ∀ v e, D.up e v ≠ 0 →
    D.boundary (D.b (D.pv v) (D.pe e)) e = D.a (D.pe e) e - D.a (D.pv v) e
  axis : ∀ v, ∑ e ∈ D.stars v, D.up e v * D.a (D.pv v) e =
    if v = D.root then 1 else 0
  missing : ∀ v e, D.up e v ≠ 0 → e ∉ D.stars v →
    D.a (D.pv v) e = 0 ∧ ∀ t ∈ D.tops e, D.down t e * D.h (D.pv v) t = 0
  triangle : ∀ v t, D.h (D.pv v) t ≠ 0 →
    ∑ e ∈ D.stars v, (if t ∈ D.tops e then D.up e v * D.down t e else 0) = 0
  ordinary : ∀ e, ¬D.tangent e → e ∉ D.exc →
    D.a (D.pe e) e = 0 ∧ ∀ t ∈ D.tops e, D.down t e * D.h (D.pe e) t = 0
  leaf_mem : ∀ e, D.tangent e → D.up e (D.leaf e) ≠ 0
  unique : ∀ e f, D.tangent e → D.tangent f → D.up f (D.leaf e) ≠ 0 → f = e

variable {D}

theorem select (R : D.Rules) {e : E} {v : V} (inc : D.up e v ≠ 0) :
    D.C e = D.corrected (D.pv v) e := by
  have de : D.boundary (D.h (D.pv v)) e =
      D.boundary (D.b (D.pv v) (D.pe e)) e + D.boundary (D.h (D.pe e)) e := by
    unfold boundary
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [←mul_add]
    exact congrArg (D.down t e * ·) (R.cocycle _ _ _ _).symm
  unfold C corrected
  rw [de,R.pair v e inc]
  abel

omit [DecidableEq V] [DecidableEq T] in
theorem vanishing (D : Data I V E T) {e : E} {i : I}
    (miss : D.a i e = 0 ∧ ∀ t ∈ D.tops e, D.down t e * D.h i t = 0) :
    D.corrected i e = 0 := by
  unfold corrected boundary
  rw [miss.1,zero_add]
  exact sum_eq_zero miss.2

theorem star_mem (R : D.Rules) {e : E} {v : V}
    (inc : D.up e v ≠ 0) (ne : D.C e ≠ 0) : e ∈ D.stars v := by
  by_contra out
  exact ne ((select R inc).trans (D.vanishing (R.missing v e inc out)))

theorem tangent_of_active (R : D.Rules) {e : E}
    (ne : D.C e ≠ 0) (out : e ∉ D.exc) : D.tangent e := by
  by_contra ord
  exact ne (D.vanishing (R.ordinary e ord out))

#print axioms select
#print axioms star_mem
#print axioms tangent_of_active

end Data
end ThreeCubesResearch.ICN.Octant
