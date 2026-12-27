import Dec26GUMoving
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A specialization of the integral norm grid with six coefficients, a single
integer slope and one of two prescribed units. -/

namespace ThreeCubesResearch.Linked
open NormGrid GUMoving EisensteinResidual QuadraticAlgebra SumOfThreeCubes

def unit (plain : Bool) : Eis := if plain then 1 else twist

def col (s : ℤ) (B C : V) : Vec Eis := psi B (sc s C)

def P (n s : ℤ) (B C : V) : V := NormGrid.mul n C (R n (col s B C))

def pairX (plain : Bool) (n s : ℤ) (B C : V) : ℤ :=
  if plain then -Y n B (sc s C) else X n B (sc s C)

def pairY (plain : Bool) (n s : ℤ) (B C : V) : ℤ :=
  if plain then X n B (sc s C)-Y n B (sc s C) else Y n B (sc s C)

def bal (plain : Bool) (n s : ℤ) (B C : V) :=
  pairX plain n s B C + pairY plain n s B C - N n C

def Row (plain : Bool) (n s : ℤ) (B C : V) : Prop :=
  (P n s B C).s = 1 ∧ (P n s B C).t = 0 ∧ bal plain n s B C = 0

variable {plain : Bool} {n s : ℤ} {B C : V}

theorem col_eq (plain : Bool) (n s : ℤ) (B C : V) :
    N (n:Eis) (col s B C)=unit plain*pair (pairX plain n s B C) (pairY plain n s B C) := by
  rw [col,column]
  cases plain
  · rfl
  simp only [unit,pairX,pairY,↓reduceIte,one_mul]
  apply QuadraticAlgebra.ext <;> simp only [pair,twist,re_mul,im_mul] <;> ring

theorem norm_unit (plain : Bool) : (unit plain).norm=1 := by
  cases plain
  · change twist.norm=1
    rw [norm_formula]
    norm_num [twist]
  simp [unit]

theorem Row.decode (h : Row plain n s B C) :
    pairX plain n s B C ^ 3 + pairY plain n s B C ^ 3 + (-(P n s B C).r)^3=n := by
  have nz : unit plain ≠ 0 := fun e => by
    have eq := norm_unit plain
    rw [e,norm_formula] at eq
    norm_num at eq
  have u : Lift n (unit plain) C (col s B C)
      (pair (pairX plain n s B C) (pairY plain n s B C)) (-(P n s B C).r) := by
    refine ⟨nz,col_eq ..,?_,?_⟩
    · rw [norm_unit]
      change P n s B C = _
      apply Vec.ext <;> simp [thetaSub,sc,h.1,h.2.1]
    rw [norm_unit,one_pow,one_mul]
    exact (sub_eq_zero.mp h.2.2).symm
  exact u.sound

theorem marked (plain : Bool) (n s : ℤ) (B C : V) :
    3*s ∣ (if plain then pairY plain n s B C else pairX plain n s B C-pairY plain n s B C) := by
  let v (U W : V) := U.r^2*W.r+n*U.s^2*W.s+n^2*U.t^2*W.t-
    n*(U.r*U.s*W.t+U.r*W.s*U.t+W.r*U.s*U.t)
  refine ⟨-v B C-s*v C B,?_⟩
  cases plain <;> simp only [pairX,pairY,Bool.false_eq_true,↓reduceIte,X,Y,mix,sc,v] <;> ring

theorem sufficient (h : ∃ s B C, Row (decide (9∣n)) n s B C) : IsSumOfThreeCubes n := by
  obtain ⟨s,B,C,r⟩ := h
  exact ⟨_,_,_,r.decode.symm⟩

#print axioms Row.decode
#print axioms marked
#print axioms sufficient
end ThreeCubesResearch.Linked
