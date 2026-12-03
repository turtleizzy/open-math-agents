import Mathlib.Tactic

/-! Finite polynomial certificates for the radial pencil through (1,2,3)
and the tangent parametrization at (2,3,1). Coefficients are in ascending
order. The list representation allows the kernel to check the identities. -/
namespace ThreeCubesResearch.RadialRankTwoPoleBound

open Polynomial

abbrev K := ZMod 67
abbrev Dense := List K

noncomputable def decode : Dense → K[X]
  | [] => 0
  | a :: p => C a + X * decode p

private def plus : Dense → Dense → Dense
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

private def scale (c : K) (p : Dense) : Dense := p.map (c * ·)

private def times : Dense → Dense → Dense
  | [], _ => []
  | a :: p, q => plus (scale a q) (0 :: times p q)

private def minus (p q : Dense) := plus p (scale (-1) q)
private def square (p : Dense) := times p p
private def cube (p : Dense) := times p (square p)

private def weighted (i : ℕ) : Dense → Dense
  | [] => []
  | a :: p => (i*a) :: weighted (i+1) p

private def der (p : Dense) := weighted 1 p.tail

private theorem decode_plus (p q : Dense) : decode (plus p q) = decode p + decode q := by
  induction p generalizing q with
  | nil => simp [plus, decode]
  | cons a p ih => cases q with
    | nil => simp [plus, decode]
    | cons b q => simp only [plus, decode, map_add, ih]; ring

private theorem decode_scale (c : K) (p : Dense) : decode (scale c p) = C c * decode p := by
  induction p with
  | nil => simp [scale, decode]
  | cons a p ih =>
    change C (c*a) + X * decode (scale c p) = C c * (C a + X * decode p)
    rw [map_mul, ih]; ring

private theorem decode_times (p q : Dense) : decode (times p q) = decode p * decode q := by
  induction p with
  | nil => simp [times, decode]
  | cons a p ih => simp only [times, decode_plus, decode_scale, decode, ih, map_zero]; ring

private theorem decode_weighted (i : ℕ) (p : Dense) :
    decode (weighted i p) = C (i:K) * decode p + X * (decode p).derivative := by
  induction p generalizing i with
  | nil => simp [weighted, decode]
  | cons a p ih =>
    simp only [weighted, decode, ih, map_mul, Nat.cast_add, Nat.cast_one, map_add, map_one,
      derivative_C, derivative_mul, derivative_X]
    ring

private theorem decode_der (p : Dense) : decode (der p) = (decode p).derivative := by
  cases p with
  | nil => simp [der, weighted, decode]
  | cons a p => simp [der, decode, decode_weighted, derivative_mul]

private def zeroTest (p : Dense) : Bool := p.all (· == 0)

private theorem decode_zero {p : Dense} (h : zeroTest p = true) : decode p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hp : a = 0 ∧ zeroTest p = true := by simpa [zeroTest] using h
    simp [decode, hp.1, ih hp.2]

private def same (p q : Dense) := zeroTest (minus p q)

private theorem same_decode {p q : Dense} (h : same p q = true) : decode p = decode q := by
  have e := decode_zero h
  simp only [minus, decode_plus, decode_scale, map_neg, map_one, neg_one_mul] at e
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e)

private structure Chart where
  num : Dense
  den : Dense
  fourth : Dense
  first : Dense

private def chart : Chart :=
  ⟨[693,2079,6111,13685], [171,1377,3393,13195], [-63,27,243,665], [-180,-540,-1116,-4340]⟩

theorem sample_parametrization (t : ℤ) :
    let r := 9*t+1
    let s := -4*t
    let f := r^3+s^3+(-4)^3
    let m := 2*r^2+3*s^2+(-4)^2
    let x := 2*f-3*m*r
    let y := 3*f-3*m*s
    let z := f+12*m
    f = 665*t^3+243*t^2+27*t-63 ∧ x = -4340*t^3-1116*t^2-540*t-180 ∧
    y-2*x = 13195*t^3+3393*t^2+1377*t+171 ∧ z-3*x = 13685*t^3+6111*t^2+2079*t+693 ∧
    x^3+y^3+z^3 = 36*f^3 := by
  dsimp
  repeat' constructor
  all_goals ring

local infixl:60 " +ₚ " => plus
local infixl:60 " -ₚ " => minus
local infixl:70 " *ₚ " => times

private def midB := scale 4 chart.den +ₚ scale 9 chart.num
private def midC := scale 2 (square chart.den) +ₚ scale 3 (square chart.num)
private def lastD := cube chart.den +ₚ cube chart.num
private def h0 := square midB -ₚ scale 36 midC
private def h1 := midB *ₚ midC -ₚ scale 36 lastD
private def h2 := square midC -ₚ midB *ₚ lastD
private def sigma := scale 36 lastD -ₚ midB *ₚ midC

def twist : Dense := [16,4,14,13,16,27,15,43,2,55,26,62,57,12,25,6,11,57,8]
def oldDiff : Dense := [32,54,38,66,51,29,37,43,7,25,35,36,46,21]
def newDiff : Dense := [51,53,28,35,24,43,9,21,33,45,48,5,19,30]
def wronskian : Dense := [14,60,63,38,39,18,55,61,16,41,34,4,30,39,14,25,17,13,59,48,24,20,44,7,43]
def chordPole : Dense := [48,15,46,32,32,62,12]
def tangentPole : Dense := [41,22,8,23,32,2,59,32,26,31]

private def hessian (u v : Dense) := h0 *ₚ square u +ₚ h1 *ₚ u *ₚ v +ₚ h2 *ₚ square v

private def ordinate (u v w : Dense) :=
  let y0 := scale (-36^2) lastD +ₚ scale 72 (midB *ₚ midC) -ₚ cube midB
  let y := y0 *ₚ cube u +ₚ scale 108 (h2 *ₚ square u *ₚ v) +ₚ
    scale 3 (midB *ₚ h2 *ₚ u *ₚ square v) +ₚ midC *ₚ h2 *ₚ cube v
  scale 2 y +ₚ scale 36 (sigma *ₚ cube w)

private def differentialNumerator (u v w : Dense) :=
  let x := hessian u v
  scale 3 (twist *ₚ (w *ₚ der x -ₚ scale 2 (x *ₚ der w))) -ₚ der twist *ₚ x *ₚ w

private def chordFourth :=
  let x := chart.first
  let y := scale 2 x +ₚ chart.den
  let z := scale 3 x +ₚ chart.num
  let w := chart.fourth
  let mBT := square x +ₚ scale 2 (square y) +ₚ scale 3 (square z) -ₚ scale 36 (square w)
  let mTB := x +ₚ scale 4 y +ₚ scale 9 z -ₚ scale 36 w
  mBT -ₚ mTB *ₚ w

private def tangentFourth :=
  cube (scale (-1) midB) +ₚ cube (scale 36 chart.den -ₚ scale 2 midB) +ₚ
    cube (scale 36 chart.num -ₚ scale 3 midB)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem chart_polynomials :
    decode twist = decode (scale (36^2) (square sigma -ₚ scale 4 (h0 *ₚ h2))) ∧
    decode chordPole = decode chordFourth ∧ decode tangentPole = decode tangentFourth := by
  refine ⟨same_decode ?_, same_decode ?_, same_decode ?_⟩ <;> decide +kernel

theorem chart_differentials :
    decode (differentialNumerator [1] [0] [1]) = decode oldDiff * decode (ordinate [1] [0] [1]) ∧
    decode (differentialNumerator chart.first [1] chart.fourth) =
      decode newDiff * decode (ordinate chart.first [1] chart.fourth) := by
  rw [← decode_times, ← decode_times]
  exact ⟨same_decode (by decide +kernel), same_decode (by decide +kernel)⟩

theorem chart_wronskian : decode wronskian =
    decode oldDiff * (decode newDiff).derivative - decode newDiff * (decode oldDiff).derivative := by
  have eqn := same_decode (p := wronskian) (q := oldDiff *ₚ der newDiff -ₚ newDiff *ₚ der oldDiff)
    (by decide +kernel)
  simpa [minus, decode_plus, decode_scale, decode_times, decode_der, sub_eq_add_neg] using eqn

private theorem coprime_of_table (p q u v : Dense) (h : same (u *ₚ p +ₚ v *ₚ q) [1] = true) :
    IsCoprime (decode p) (decode q) := by
  refine ⟨decode u, decode v, ?_⟩
  simpa [decode_plus, decode_times, decode] using same_decode h

theorem chart_coprimalities :
    IsCoprime (decode twist) (decode twist).derivative ∧
    IsCoprime (decode oldDiff) (decode newDiff) ∧
    IsCoprime (decode wronskian) (decode wronskian).derivative ∧
    IsCoprime (decode chordPole) (decode chordPole).derivative ∧
    IsCoprime (decode tangentPole) (decode tangentPole).derivative := by
  simp only [← decode_der]
  refine ⟨coprime_of_table _ _ [25,8,62,7,48,49,15,31,0,52,5,27,6,30,45,44,53]
    [51,55,64,44,62,33,27,51,24,9,23,17,33,32,12,13,34,38] ?_,
    coprime_of_table _ _ [25,54,64,22,28,64,28,7,66,59,49,65,25]
    [29,33,23,2,27,47,47,42,11,55,14,11,16] ?_,
    coprime_of_table _ _ [33,17,65,37,12,14,34,58,59,29,2,22,52,0,33,13,55,64,9,25,10,0,47]
    [18,57,35,13,24,58,58,64,60,17,46,60,51,46,50,60,50,26,57,21,36,30,18,12] ?_,
    coprime_of_table _ _ [42,19,28,14,32] [22,66,21,32,3,17] ?_,
    coprime_of_table _ _ [63,46,30,10,11,29,13,12] [41,59,60,35,26,3,38,13,21] ?_⟩ <;> decide +kernel

def sectionDegree (a b : ℤ) : ℤ := 27*a^2+18*a*b+9*b^2-18*a-6*b

theorem small_sections {a b : ℤ} (h : sectionDegree a b ≤ 9) :
    (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=-1) ∨ (a=1 ∧ b=0) := by
  have eqn : sectionDegree a b = 3*((3*a+b-1)^2+2*b^2-1) := by unfold sectionDegree; ring
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    rw [eqn] at h
    constructor <;> by_contra! hh
    · nlinarith [sq_nonneg (3*a+b-1), mul_nonneg (show 0 ≤ -b-2 by omega) (show 0 ≤ -b+2 by omega)]
    · nlinarith [sq_nonneg (3*a+b-1), mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ b+2 by omega)]
  have ha : -2 ≤ 3*a+b-1 ∧ 3*a+b-1 ≤ 2 := by
    rw [eqn] at h
    constructor <;> by_contra! hh
    · have hq := mul_nonneg (show 0 ≤ -(3*a+b-1)-3 by omega) (show 0 ≤ -(3*a+b-1)+3 by omega)
      nlinarith [sq_nonneg b]
    · have hq := mul_nonneg (show 0 ≤ (3*a+b-1)-3 by omega) (show 0 ≤ (3*a+b-1)+3 by omega)
      nlinarith [sq_nonneg b]
  have hr : 0 ≤ a ∧ a ≤ 1 := by omega
  have ha0 : a = 0 ∨ a = 1 := by omega
  have hb0 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl | rfl <;>
    first | (solve | norm_num) | norm_num [sectionDegree] at h

#print axioms chart_polynomials
#print axioms chart_differentials
#print axioms chart_wronskian
#print axioms chart_coprimalities
#print axioms small_sections

end ThreeCubesResearch.RadialRankTwoPoleBound
