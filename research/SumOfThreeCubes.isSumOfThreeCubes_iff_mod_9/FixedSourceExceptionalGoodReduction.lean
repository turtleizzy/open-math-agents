import FixedSourceExceptionalRank

/-! Squarefreeness certificates for the quartic branch forms at the good
primes used to detect four independent points. A fifth good reduction rules
out rational 13-primary torsion by its point count. -/
namespace ThreeCubesResearch.FixedSourceExceptionalGoodReduction
open CubicGapExceptionalContraction FixedSourceExceptionalRank Polynomial
open FixedSourceExceptionalFiber

theorem smooth11 : coefficients 11=(2,9,0,10,5) ∧
    (let D := (-2*5*polar (2:Polynomial (ZMod 11)) 9 0 10 2 1 X 1)^2-4*(5*polar 2 9 0 10 X 1 2 1)*((X^2-5)*CubicGapExceptionalContraction.slope 2 9 0 10 5 X 1); D=4*X^4+X^3+2*X-2 ∧ (2*X^2-4*X+4)*D+(5*X^3+2*X^2+3*X-1)*D.derivative=1) := by
  refine ⟨by decide +kernel,?_⟩
  dsimp only
  have ch : (11:Polynomial (ZMod 11))=0 := CharP.cast_eq_zero _ 11
  have h : (-2*5*polar (2:Polynomial (ZMod 11)) 9 0 10 2 1 X 1)^2-4*(5*polar 2 9 0 10 X 1 2 1)*((X^2-5)*CubicGapExceptionalContraction.slope 2 9 0 10 5 X 1)=4*X^4+X^3+2*X-2 := by
    dsimp [polar,CubicGapExceptionalContraction.slope]
    linear_combination (736*X^4+8509*X^3+37800*X^2+45818*X+17182)*ch
  rw [h]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,derivative_neg,
    zero_mul,zero_add,mul_one,map_natCast,map_ofNat]
  linear_combination (8*X^6+3*X^5+6*X^4+X^3-X^2+2*X-1)*ch

theorem smooth13 : coefficients 13=(0,6,0,10,2) ∧
    (let D := (-2*2*polar (0:Polynomial (ZMod 13)) 6 0 10 2 1 X 1)^2-4*(2*polar 0 6 0 10 X 1 2 1)*((X^2-2)*CubicGapExceptionalContraction.slope 0 6 0 10 2 X 1); D=4*X^4+4*X^3+2*X^2-5*X+5 ∧ (2*X+1)*D+(6*X^2-2*X+6)*D.derivative=1) := by
  refine ⟨by decide +kernel,?_⟩
  dsimp only
  have ch : (13:Polynomial (ZMod 13))=0 := CharP.cast_eq_zero _ 13
  have h : (-2*2*polar (0:Polynomial (ZMod 13)) 6 0 10 2 1 X 1)^2-4*(2*polar 0 6 0 10 X 1 2 1)*((X^2-2)*CubicGapExceptionalContraction.slope 0 6 0 10 2 X 1)=4*X^4+4*X^3+2*X^2-5*X+5 := by
    dsimp [polar,CubicGapExceptionalContraction.slope]
    linear_combination (44*X^4+620*X^3+1750*X^2+1241*X-89)*ch
  rw [h]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,derivative_neg,
    zero_mul,zero_add,mul_one,map_natCast,map_ofNat]
  linear_combination (8*X^5+4*X^4+8*X^3+2*X^2+3*X-2)*ch

theorem smooth17 : coefficients 17=(14,1,0,6,14) ∧
    (let D := (-2*14*polar (14:Polynomial (ZMod 17)) 1 0 6 2 1 X 1)^2-4*(14*polar 14 1 0 6 X 1 2 1)*((X^2-14)*CubicGapExceptionalContraction.slope 14 1 0 6 14 X 1); D=2*X^4-6*X^3+2*X^2-2*X-4 ∧ (4*X^2+2*X+6)*D+(-X^3-4*X^2-X-4)*D.derivative=1) := by
  refine ⟨by decide +kernel,?_⟩
  dsimp only
  have ch : (17:Polynomial (ZMod 17))=0 := CharP.cast_eq_zero _ 17
  have h : (-2*14*polar (14:Polynomial (ZMod 17)) 1 0 6 2 1 X 1)^2-4*(14*polar 14 1 0 6 X 1 2 1)*((X^2-14)*CubicGapExceptionalContraction.slope 14 1 0 6 14 X 1)=2*X^4-6*X^3+2*X^2-2*X-4 := by
    dsimp [polar,CubicGapExceptionalContraction.slope]
    linear_combination (46*X^4-8986*X^3+4806302*X^2+571490*X+10884)*ch
  rw [h]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,derivative_neg,
    zero_mul,zero_add,mul_one,map_natCast,map_ofNat]
  linear_combination (-2*X^5+4*X^4-4*X^3+4*X^2-2*X-1)*ch

theorem smooth31 : coefficients 31=(15,2,0,11,19) ∧
    (let D := (-2*19*polar (15:Polynomial (ZMod 31)) 2 0 11 2 1 X 1)^2-4*(19*polar 15 2 0 11 X 1 2 1)*((X^2-19)*CubicGapExceptionalContraction.slope 15 2 0 11 19 X 1); D=10*X^4-3*X^3+5*X^2-3*X+11 ∧ (2*X^2-10*X-11)*D+(15*X^3+13*X^2+11*X+11)*D.derivative=1) := by
  refine ⟨by decide +kernel,?_⟩
  dsimp only
  have ch : (31:Polynomial (ZMod 31))=0 := CharP.cast_eq_zero _ 31
  have h : (-2*19*polar (15:Polynomial (ZMod 31)) 2 0 11 2 1 X 1)^2-4*(19*polar 15 2 0 11 X 1 2 1)*((X^2-19)*CubicGapExceptionalContraction.slope 15 2 0 11 19 X 1)=10*X^4-3*X^3+5*X^2-3*X+11 := by
    dsimp [polar,CubicGapExceptionalContraction.slope]
    linear_combination (186*X^4-19679*X^3+7772689*X^2+1701265*X+60275)*ch
  rw [h]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,derivative_neg,
    zero_mul,zero_add,mul_one,map_natCast,map_ofNat]
  linear_combination (20*X^6+9*X^5+13*X^4+13*X^3-X^2-5)*ch

theorem smooth53 : coefficients 53=(39,26,0,29,47) ∧
    (let D := (-2*47*polar (39:Polynomial (ZMod 53)) 26 0 29 2 1 X 1)^2-4*(47*polar 39 26 0 29 X 1 2 1)*((X^2-47)*CubicGapExceptionalContraction.slope 39 26 0 29 47 X 1); D=-17*X^4+20*X^3+22*X^2-15*X-22 ∧ (-4*X^2+2*X+10)*D+(X^3+7*X^2-26*X+10)*D.derivative=1) := by
  refine ⟨by decide +kernel,?_⟩
  dsimp only
  have ch : (53:Polynomial (ZMod 53))=0 := CharP.cast_eq_zero _ 53
  have h : (-2*47*polar (39:Polynomial (ZMod 53)) 26 0 29 2 1 X 1)^2-4*(47*polar 39 26 0 29 X 1 2 1)*((X^2-47)*CubicGapExceptionalContraction.slope 39 26 0 29 47 X 1)=-17*X^4+20*X^3+22*X^2-15*X-22 := by
    dsimp [polar,CubicGapExceptionalContraction.slope]
    linear_combination (112701*X^4+2987536*X^3+532972774*X^2+286357255*X+37403622)*ch
  rw [h]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,derivative_neg,
    zero_mul,zero_add,mul_one,map_natCast,map_ofNat]
  linear_combination (-10*X^5+38*X^4-31*X^3-7*X^2+12*X-7)*ch

def normalized11 : List (Pt 11) := (0,0,1) :: ((List.range 11).map (fun t => (0,1,(t:ZMod 11)))) ++
  (List.range 11).flatMap (fun s => (List.range 11).map (fun t => (1,(s:ZMod 11),(t:ZMod 11))))

theorem count11 : (normalized11.filter (fun v => model (coefficients 11) v=0)).length=18 := by
  decide +kernel

#print axioms smooth11
#print axioms smooth13
#print axioms smooth17
#print axioms smooth31
#print axioms smooth53
#print axioms count11
end ThreeCubesResearch.FixedSourceExceptionalGoodReduction
