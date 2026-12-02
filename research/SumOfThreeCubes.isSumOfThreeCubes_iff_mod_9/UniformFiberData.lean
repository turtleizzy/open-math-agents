import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact Bézout cofactors for the degree-eighteen fibers over F₁₀₁.
The identities are certified at 37 distinct inputs and have degree at most 36. -/

namespace ThreeCubesResearch.UniformFiberBezout
open Polynomial
abbrev F := ZMod 101
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def center : Fin 14 → Fin 4 → ℤ := ![![10,80,26,45],
  ![10,80,26,45],
  ![32,65,81,38],
  ![32,65,81,38],
  ![75,18,2,58],
  ![10,10,7,43],
  ![97,45,73,88],
  ![51,43,12,62],
  ![36,12,20,83],
  ![51,43,12,62],
  ![79,2,95,37],
  ![47,15,55,17],
  ![83,59,67,69],
  ![2,14,83,35]]

def omitZero : Fin 14 → Bool := ![true, false, true, false, true, true, true, false, false, false, true, true, true, true]

private def leftCert : Fin 14 → Fin 3 → List ℤ := ![![[63,99,82,27,28,49,62,9,88,53,5,30,2,65,10,16,84,29], [66,43,71,67,74,78,24,72,36,0,4,1,86,18,76,6,54,78], [64,89,41,53,72,44,2,16,42,10,25,68,78,19,30,84,81,65]],
  ![[9,8,26,18,41,41,43,56,64,27,77,11,86,27,46,91,49,72], [22,74,89,91,3,15,96,99,41,97,16,88,66,87,78,32,18,16], [77,9,62,9,41,44,27,18,64,27,47,92,86,43,75,28,44,89]],
  ![[81,6,72,3,80,99,3,91,10,51,24,50,6,63,34,42,77,35], [80,6,74,44,24,52,45,66,39,99,28,2,60,1,24,92,4,15], [12,29,53,21,92,27,20,86,38,38,21,63,70,83,73,2,47,93]],
  ![[46,82,21,65,50,9,53,39,16,79,60,2,38,54,80,19,46,46], [82,33,75,96,78,50,40,71,35,91,55,0,80,40,76,50,96,60], [36,80,67,63,72,100,52,82,68,79,54,36,27,75,13,34,58,4]],
  ![[26,62,26,40,40,64,24,74,55,51,45,44,97,81,35,23,76,3], [49,13,51,99,41,48,55,38,6,69,45,51,71,64,55,38,62,28], [95,16,24,1,91,97,25,35,66,86,37,87,47,20,17,1,3,22]],
  ![[13,57,37,5,91,74,5,21,21,10,61,11,57,44,0,90,42,93], [94,38,52,53,90,67,6,95,98,46,62,54,29,100,32,40,61,73], [57,64,100,43,32,98,53,73,59,4,33,33,41,51,25,48,60,68]],
  ![[12,83,11,47,20,53,64,76,30,92,74,87,9,88,85,53,87,5], [65,57,96,5,70,78,5,48,55,28,73,42,78,78,93,18,64,90], [6,92,65,24,62,97,35,84,4,39,94,72,93,21,80,69,90,56]],
  ![[40,68,44,0,62,40,67,79,66,100,84,22,5,35,64,73,45], [91,60,44,0,7,77,24,9,63,81,63,52,60,16,0,30,53,23], [42,30,70,5,43,83,80,89,37,40,82,30,10,16,18,12,79,33]],
  ![[99,84,81,74,9,60,87,76,39,6,92,19,31,45,28,48,5,51], [69,24,15,23,16,70,3,12,57,55,24,24,56,38,27,44,3,10], [31,87,36,45,42,26,60,51,13,76,30,52,95,47,52,83,56,60]],
  ![[40,68,44,0,62,40,67,79,66,100,84,22,5,35,64,73,45], [91,60,44,0,7,77,24,9,63,81,63,52,60,16,0,30,53,23], [42,30,70,5,43,83,80,89,37,40,82,30,10,16,18,12,79,33]],
  ![[13,3,45,58,78,47,88,83,52,73,7,93,21,35,96,75,82,16], [95,52,28,25,20,52,80,89,83,88,55,86,82,16,30,33,9,56], [97,79,16,37,79,97,54,93,44,73,85,97,32,12,57,72,4,88]],
  ![[38,90,14,4,48,59,80,40,82,84,23,74,93,92,82,74,38,46], [51,80,34,52,96,87,30,28,39,97,36,13,52,94,51,87,95,34], [0,63,20,59,98,65,45,20,4,100,59,100,17,16,22,34,17,100]],
  ![[13,67,33,46,66,87,43,49,24,9,12,39,35,13,7,51,93,43], [25,48,9,100,46,0,89,54,53,48,55,91,80,61,62,33,62,39], [6,57,34,63,98,40,81,40,18,89,30,69,65,27,9,66,13,11]],
  ![[63,59,27,26,30,43,87,66,44,50,0,43,65,47,76,19,82,45], [59,53,67,18,3,27,63,31,15,46,95,53,76,27,4,61,51,63], [14,69,40,49,63,17,5,12,51,24,28,36,53,21,2,47,95,11]]]

private def rightCert : Fin 14 → Fin 3 → List ℤ := ![![[8,27,93,63,90,1,84,83,28,6,49,20,57,54,73,74,15,16], [31,24,57,4,88,32,76,51,98,10,90,75,77,72,17,70,90,29], [99,79,39,20,39,65,56,60,77,7,72,46,21,88,29,95,58,64]],
  ![[91,66,90,76,8,63,90,34,3,5,3,22,82,95,4,19,48,19], [93,70,50,57,1,7,84,20,86,39,54,14,90,31,40,44,69,95], [14,21,98,82,85,86,28,10,59,8,38,61,10,5,56,10,80,70]],
  ![[41,92,46,91,27,70,0,35,6,53,93,64,75,32,73,80,84,29], [45,75,43,33,67,6,35,96,86,93,58,56,65,13,69,37,34,77], [94,21,41,11,26,64,63,11,58,41,23,4,97,34,94,54,2,19]],
  ![[55,18,91,88,39,79,25,71,24,27,74,98,2,51,58,45,88,88], [50,93,9,62,9,7,63,44,1,77,96,72,81,60,50,65,75,9], [43,95,22,61,29,80,57,3,51,73,30,72,36,47,64,96,100,87]],
  ![[76,28,19,80,94,32,59,1,59,27,87,92,71,70,49,9,48,71], [94,54,30,58,42,20,78,60,55,93,35,89,83,70,18,9,71,6], [7,35,78,19,60,95,84,12,5,18,59,98,81,12,16,74,13,28]],
  ![[30,40,86,82,99,82,11,87,43,68,87,18,0,75,35,30,56,23], [60,15,81,100,60,3,54,18,14,95,31,29,48,55,65,55,30,21], [55,34,84,25,70,61,84,43,42,67,30,58,83,48,76,92,80,57]],
  ![[58,54,61,38,30,0,1,88,2,74,19,78,43,39,62,76,82,14], [46,48,41,46,73,51,51,49,78,90,80,4,91,42,61,28,2,47], [98,76,82,44,6,51,32,34,60,77,61,94,36,19,77,66,94,54]],
  ![[41,61,74,14,14,21,16,13,4,23,88,52,61,94,67,38,76], [85,52,76,77,12,50,74,73,64,81,28,60,46,60,6,88,17,15], [37,60,71,48,12,83,0,49,84,71,17,24,72,58,2,52,80,82]],
  ![[60,30,65,16,91,31,12,90,58,86,80,85,42,83,58,8,28,23], [97,94,92,25,67,100,35,91,41,23,67,71,3,49,70,87,2,74], [12,58,93,40,54,51,40,62,15,62,58,24,91,2,42,16,11,19]],
  ![[41,61,74,14,14,21,16,13,4,23,88,52,61,94,67,38,76], [85,52,76,77,12,50,74,73,64,81,28,60,46,60,6,88,17,15], [37,60,71,48,12,83,0,49,84,71,17,24,72,58,2,52,80,82]],
  ![[63,29,8,42,25,24,43,76,69,44,45,71,73,14,68,98,16,45], [27,71,52,44,15,49,99,27,84,31,3,19,44,42,95,80,97,20], [20,46,60,44,74,31,96,87,81,67,58,5,82,84,98,18,38,28]],
  ![[68,97,36,84,33,61,63,59,38,20,99,99,61,97,12,95,91,57], [14,3,57,24,79,80,51,36,57,94,14,8,49,7,90,74,61,92], [78,83,5,19,48,3,18,7,56,27,61,82,71,56,28,66,86,90]],
  ![[37,9,86,19,66,78,10,7,47,64,77,88,0,9,18,71,55,20], [43,52,37,73,36,34,71,73,2,42,73,78,36,39,95,11,73,28], [68,14,72,9,3,2,76,27,14,41,68,12,37,66,75,60,65,55]],
  ![[0,63,71,12,20,74,57,41,46,53,75,58,25,88,96,18,79,84], [83,34,32,92,6,63,55,50,3,97,68,51,4,14,53,97,32,93], [99,77,67,43,39,90,37,47,54,55,12,3,8,20,96,47,63,36]]]

def rvec {R : Type*} [CommRing R] (y : R) : Fin 4 → R :=
  ![1+27*y^9,9*y^3-1-27*y^9,9*y^3-27*y^6,3*y-9*y^4+27*y^7]

def rho {R : Type*} (o : Bool) (q : Fin 4 → R) : Fin 4 → R :=
  if o then ![q 2,q 0,q 1,q 3] else ![q 0,q 2,q 1,q 3]

def mix {R : Type*} [CommRing R] (p q : Fin 4 → R) : R :=
  p 0^2*q 0+p 1^2*q 1+p 2^2*q 2-p 3^2*q 3

def chord {R : Type*} [CommRing R] (p : Fin 4 → R) (o : Bool) (y : R) (i : Fin 4) : R :=
  let q := rho o (rvec y)
  mix q p*p i-mix p q*q i

def point (j : Fin 14) (i : Fin 4) : F := (center j i : ℤ)
private def ev (l : List ℤ) (x : ℤ) : ℤ := l.foldr (fun c z => c+x*z) 0
private noncomputable def poly : List ℤ → F[X]
  | [] => 0
  | c::tail => C (c:F)+X*poly tail

private theorem eval_poly (l : List ℤ) (x : ℤ) : (poly l).eval (x:F)=((ev l x:ℤ):F) := by
  induction l with
  | nil => simp [poly,ev]
  | cons a l ih => simp [poly,ev] at *; rw [ih]; simp

private theorem bound_poly (l : List ℤ) : (poly l).natDegree≤l.length := by
  induction l with
  | nil => simp [poly]
  | cons c l ih =>
    grw [poly,natDegree_add_le,natDegree_C,natDegree_mul_le,natDegree_X,ih]
    simp [add_comm]

noncomputable def positiveDegreeForm {R : Type*} [CommRing R] (p : Fin 4 → R) (o : Bool) (i : Fin 4) : R[X] :=
  chord (fun j => C (p j)) o X i

private theorem eval_form (p : Fin 4 → F) (o : Bool) (i : Fin 4) (x : F) :
    (positiveDegreeForm p o i).eval x=chord p o x i := by
  cases o <;> fin_cases i <;> simp [positiveDegreeForm,chord,mix,rho,rvec]

private theorem degree_form (p : Fin 4 → F) (o : Bool) (i : Fin 4) :
    (positiveDegreeForm p o i).natDegree≤18 := by
  cases o <;> fin_cases i <;> simp [positiveDegreeForm,chord,mix,rho,rvec] <;> compute_degree!

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

private theorem lengths : ∀ j i, (leftCert j i).length≤18 ∧ (rightCert j i).length≤18 := by
  decide +kernel

def correct (j : Fin 14) (i : Fin 3) (x : ℤ) : Bool :=
  (ev (leftCert j i) x * chord (center j) (omitZero j) x i.castSucc +
    ev (rightCert j i) x * chord (center j) (omitZero j) x 3-1)%101 == 0

def sample (i : Fin 37) : ℤ := (i.val:ℕ)

private theorem cast_chord (p : Fin 4 → ℤ) (o : Bool) (x : ℤ) (i : Fin 4) :
    ((chord p o x i : ℤ):F)=chord (fun j => (p j:F)) o (x:F) i := by
  cases o <;> fin_cases i <;> simp [chord,mix,rho,rvec]

theorem coprime_of_row (j : Fin 14) (i : Fin 3) (table : ∀ x, correct j i (sample x)=true) :
    IsCoprime (positiveDegreeForm (point j) (omitZero j) i.castSucc)
      (positiveDegreeForm (point j) (omitZero j) 3) := by
  let a := poly (leftCert j i)
  let b := poly (rightCert j i)
  let f := positiveDegreeForm (point j) (omitZero j) i.castSucc
  let g := positiveDegreeForm (point j) (omitZero j) 3
  use a,b
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun i : Fin 37 => ((sample i):F))
  · intro x y he
    apply Fin.ext
    have eq := congrArg ZMod.val he
    simpa only [sample,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega : x.val<101),
      ZMod.val_natCast_of_lt (by omega : y.val<101)] using eq
  · intro x
    have h := Int.dvd_of_emod_eq_zero (beq_iff_eq.mp (table x))
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 101).2 h
    have hp : point j = (fun i => ((center j i):F)) := rfl
    simpa [a,b,f,g,eval_poly,eval_form,hp,cast_chord] using e
  · have da : a.natDegree ≤18 := (bound_poly _).trans (lengths j i).1
    have db : b.natDegree ≤18 := (bound_poly _).trans (lengths j i).2
    have df : f.natDegree ≤18 := degree_form _ _ _
    have dg : g.natDegree ≤18 := degree_form _ _ _
    have total : (a*f+b*g-1).natDegree≤36 := by
      grw [natDegree_sub_le,natDegree_add_le,natDegree_mul_le,natDegree_mul_le,da,db,df,dg]
      norm_num
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le total

private theorem row0 : ∀ i x, correct 0 i (sample x)=true := by decide +kernel
private theorem row1 : ∀ i x, correct 1 i (sample x)=true := by decide +kernel
private theorem row2 : ∀ i x, correct 2 i (sample x)=true := by decide +kernel
private theorem row3 : ∀ i x, correct 3 i (sample x)=true := by decide +kernel
private theorem row4 : ∀ i x, correct 4 i (sample x)=true := by decide +kernel
private theorem row5 : ∀ i x, correct 5 i (sample x)=true := by decide +kernel
private theorem row6 : ∀ i x, correct 6 i (sample x)=true := by decide +kernel

theorem first_seven (j : Fin 7) : ∀ i x, correct ⟨j.val,by omega⟩ i (sample x)=true := by
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
#print axioms coprime_of_row
end ThreeCubesResearch.UniformFiberBezout
