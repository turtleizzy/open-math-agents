import FixedSourceExceptionalSections
import Mathlib

/-! Four independent reduction characters for the fixed-source cubic at
center (1,2,3) and first parameter (2,1). The certificates work directly on
the smooth projective plane models using lines and their third intersections. -/
namespace ThreeCubesResearch.FixedSourceExceptionalRank
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalTangentChart TangentPencil
open FixedSourceExceptionalFiber FixedSourceExceptionalSections

abbrev Pt (p : ℕ) := ZMod p × ZMod p × ZMod p
abbrev Co (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p × ZMod p
variable {p : ℕ} [NeZero p]

def model (data : Co p) (v : Pt p) : ZMod p :=
  curve data.1 data.2.1 data.2.2.1 data.2.2.2.1 data.2.2.2.2 2 1 v.1 v.2.1 v.2.2

def lin (a : ZMod p) (v : Pt p) (b : ZMod p) (w : Pt p) : Pt p :=
  (a*v.1+b*w.1,a*v.2.1+b*w.2.1,a*v.2.2+b*w.2.2)

def minors (v w : Pt p) : Prop :=
  v.1*w.2.1=v.2.1*w.1 ∧ v.1*w.2.2=v.2.2*w.1 ∧ v.2.1*w.2.2=v.2.2*w.2.1
instance (v w : Pt p) : Decidable (minors v w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def grad (data : Co p) (v w : Pt p) : ZMod p :=
  (((p+1)/2 : ℕ) : ZMod p)*(model data (lin 1 v 1 w)-model data (lin 1 v (-1) w))-model data w

def normal (v : Pt p) : Pt p :=
  let a := if v.1≠0 then v.1 else if v.2.1≠0 then v.2.1 else v.2.2
  (a⁻¹*v.1,a⁻¹*v.2.1,a⁻¹*v.2.2)

def third (data : Co p) (v w : Pt p) : Pt p := Id.run do
  if v ≠ w then return normal (lin (grad data w v) v (-grad data v w) w)
  let g₁ := grad data v (1,0,0)
  let g₂ := grad data v (0,1,0)
  let g₃ := grad data v (0,0,1)
  let x : Pt p := (g₂,-g₁,0)
  let y : Pt p := (g₃,0,-g₁)
  let z : Pt p := if ¬minors v x then x else if ¬minors v y then y else (0,g₃,-g₂)
  return normal (lin (model data z) v (-grad data z v) z)

def plus (data : Co p) (O v w : Pt p) := third data O (third data v w)

def smallMultiple (data : Co p) (O v : Pt p) : ℕ → Pt p
  | 0 => O
  | k+1 => plus data O (smallMultiple data O v k) v

def sections4 (data : Co p) : List (Pt p) :=
  let a := data.1; let b := data.2.1; let c := data.2.2.1; let d := data.2.2.2.1; let k := data.2.2.2.2
  [(1,0,0),normal (first k 2 1 1 0),normal (second a b c d k 2 1 1 0),normal (first k 2 1 12 1)]

def check (data : Co p) (m : ℕ) (cycle : List (Pt p)) (logs : List ℕ) : Bool :=
  let a := data.1; let b := data.2.1; let c := data.2.2.1; let d := data.2.2.2.1; let k := data.2.2.2.2
  let O := normal (0,3*d-b*k,3*a*k-c)
  let G := cycle[1]!
  decide (cycle.length=13 ∧ logs.length=4 ∧ cycle[0]! = O ∧
    cycle.Nodup ∧ cycle.all (fun v => decide (v≠(0,0,0) ∧ model data v=0)) ∧
    (cycle.map (fun v => plus data O v G))=cycle.rotate 1 ∧
    (sections4 data).all (fun v => decide (v≠(0,0,0) ∧ model data v=0)) ∧
    ((sections4 data).map (fun v => smallMultiple data O v m))=logs.map (fun i => cycle[i]!))

def coefficients (p : ℕ) [NeZero p] : Co p :=
  let u := U (1:ZMod p) 3; let j := J (1:ZMod p) 2 3
  (surface (36:ZMod p) u,3*mix (36:ZMod p) u j,3*mix (36:ZMod p) j u,surface (36:ZMod p) j,twist (1:ZMod p) 2 3)

theorem reduction13 : check (coefficients 13) 1 [(0,1,0),(1,0,0),(1,8,9),(1,9,12),(1,12,8),(1,6,8),(1,2,12),(1,9,9),(1,2,0),(1,10,3),(1,7,4),(1,3,11),(1,9,4)] [1, 8, 0, 12] := by
  decide +kernel

theorem reduction17 : check (coefficients 17) 2 [(0,1,11),(1,4,9),(1,9,11),(1,3,14),(1,9,3),(1,11,9),(1,2,0),(1,0,0),(1,3,10),(1,4,14),(1,14,4),(1,0,2),(1,11,11)] [1, 12, 4, 7] := by
  decide +kernel

theorem reduction31 : check (coefficients 31) 3 [(0,1,15),(1,13,16),(1,23,1),(1,27,4),(1,2,0),(0,1,7),(1,29,5),(1,7,26),(1,24,10),(1,29,22),(1,3,2),(1,6,2),(1,23,16)] [1, 12, 5, 5] := by
  decide +kernel

theorem reduction53 : check (coefficients 53) 4 [(0,1,3),(1,7,39),(1,22,27),(1,5,37),(1,13,24),(1,35,47),(1,35,2),(1,41,24),(1,50,44),(1,50,45),(1,13,32),(1,52,22),(1,2,23)] [1, 6, 0, 1] := by
  decide +kernel

theorem matrix_det :
    Matrix.det (!![1,8,0,12; 1,12,4,7; 1,12,5,5; 1,6,0,1] : Matrix (Fin 4) (Fin 4) (ZMod 13))=1 := by
  decide +kernel

#print axioms reduction13
#print axioms reduction17
#print axioms reduction31
#print axioms reduction53
#print axioms matrix_det
end ThreeCubesResearch.FixedSourceExceptionalRank
