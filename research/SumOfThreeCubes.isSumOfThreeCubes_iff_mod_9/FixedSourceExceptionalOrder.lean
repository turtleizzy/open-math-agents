import FixedSourceExceptionalFiber
import Mathlib

/-! Exact F₁₇ certificate for the order-thirteen marked point of the
fixed-source cubic, with all successive line intersections given explicitly. -/
namespace ThreeCubesResearch.FixedSourceExceptionalOrder
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalTangentChart TangentPencil FixedSourceExceptionalFiber
abbrev K := ZMod 17
abbrev Pt := K×K×K

def F (v : Pt) := curve (14:K) 1 0 6 14 2 1 v.1 v.2.1 v.2.2

theorem specialization :
    let u := U (1:K) 3; let j := J (1:K) 2 3;
    surface (36:K) u=14 ∧ 3*mix (36:K) u j=1 ∧ 3*mix (36:K) j u=0 ∧
    surface (36:K) j=6 ∧ twist (1:K) 2 3=14 := by decide +kernel

def lin (a : K) (p : Pt) (b : K) (q : Pt) : Pt :=
  (a*p.1+b*q.1,a*p.2.1+b*q.2.1,a*p.2.2+b*q.2.2)

def grad (p q : Pt) := 9*(F (lin 1 p 1 q)-F (lin 1 p (-1) q))-F q

def minors (p q : Pt) := p.1*q.2.1=p.2.1*q.1 ∧ p.1*q.2.2=p.2.2*q.1 ∧ p.2.1*q.2.2=p.2.2*q.2.1
instance (p q : Pt) : Decidable (minors p q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def origin : Pt := (0,1,11)
def source : Pt := (1,0,0)
def tangentDirection : Pt := (0,1,3)

def checkThird (p q r : Pt) : Bool :=
  let raw := if p=q then lin (F tangentDirection) p (-grad tangentDirection p) tangentDirection else
    lin (grad q p) p (-grad p q) q
  decide (F p=0 ∧ F q=0 ∧ F r=0 ∧ p≠(0,0,0) ∧ q≠(0,0,0) ∧ r≠(0,0,0) ∧
    (p=q → p=source ∧ grad p tangentDirection=0 ∧ ¬minors p tangentDirection) ∧
    (p≠q → ¬minors p q) ∧ raw≠(0,0,0) ∧ minors raw r)

def triples : List (Pt×Pt×Pt) := [
  ((0,1,11),(1,13,7),(1,0,0)),
  ((1,0,0),(1,15,11),(1,4,9)),
  ((1,4,9),(1,7,3),(1,3,10)),
  ((1,3,10),(1,10,5),(1,9,11)),
  ((1,9,11),(1,5,8),(1,4,14)),
  ((1,4,14),(1,15,10),(1,3,14)),
  ((1,3,14),(1,4,13),(1,14,4)),
  ((1,14,4),(1,11,8),(1,9,3)),
  ((1,9,3),(1,3,1),(1,0,2)),
  ((1,0,2),(1,0,7),(1,11,9)),
  ((1,11,9),(1,2,14),(1,11,11)),
  ((1,11,11),(1,9,9),(1,2,0)),
  ((1,2,0),(1,15,0),(0,1,11))]

theorem order_certificate :
    origin≠source ∧ minors origin (0,(3:K)*6-1*14,(3:K)*14*14-0) ∧
    triples.length=13 ∧ triples.head?=some (origin,(1,13,7),source) ∧
    (triples.map (fun v => v.1)).Nodup ∧
    (triples.map (fun v => v.2.2))=(triples.map (fun v => v.1)).rotate 1 ∧
    triples.all (fun v => checkThird v.1 source v.2.1 && checkThird origin v.2.1 v.2.2) := by
  decide +kernel

open Polynomial in
theorem smooth_branch :
    let u := (X : Polynomial K);
    let L := 14*polar (14:Polynomial K) 1 0 6 u 1 2 1;
    let M := -2*14*polar (14:Polynomial K) 1 0 6 2 1 u 1;
    let N := (u^2-14)*CubicGapExceptionalContraction.slope (14:Polynomial K) 1 0 6 14 u 1;
    let R := M^2-4*L*N;
    R=2*u^4-6*u^3+2*u^2-2*u-4 ∧
    (4*u^2+2*u+6)*R+(-u^3-4*u^2-u-4)*R.derivative=1 := by
  dsimp only
  have ch : (17:Polynomial K)=0 := CharP.cast_eq_zero _ 17
  have id : (-2*14*polar (14:Polynomial K) 1 0 6 2 1 X 1)^2-
    4*(14*polar (14:Polynomial K) 1 0 6 X 1 2 1)*((X^2-14)*CubicGapExceptionalContraction.slope (14:Polynomial K) 1 0 6 14 X 1)
    =2*X^4-6*X^3+2*X^2-2*X-4 := by
    dsimp [polar,CubicGapExceptionalContraction.slope]
    linear_combination (46*X^4-8986*X^3+4806302*X^2+571490*X+10884)*ch
  rw [id]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,
    zero_mul,zero_add,mul_one,map_natCast,map_ofNat]
  linear_combination (-2*X^5+4*X^4-4*X^3+4*X^2-2*X-1)*ch

#print axioms specialization
#print axioms order_certificate
#print axioms smooth_branch
end ThreeCubesResearch.FixedSourceExceptionalOrder
