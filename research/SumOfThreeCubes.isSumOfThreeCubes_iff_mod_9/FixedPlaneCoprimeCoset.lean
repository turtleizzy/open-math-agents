import Mathlib

/-! Arithmetic of the rank-two coset on the plane spanned by
(1,1,2) and (1,0,-1) on the cubic surface of level ten. -/
namespace ThreeCubesResearch.FixedPlaneCoprimeCoset
set_option maxRecDepth 10000

theorem plane_equation {R : Type*} [CommRing R] (u v : R) :
    (u+v)^3+u^3+(2*u-v)^3 = u*(10*u^2-9*u*v+9*v^2) := by ring

theorem projective_transform {R : Type*} [CommRing R] (u v w : R) :
    (30*v-15*u)^2*u - (10*w)^3 + 775*u^3 =
      100*(u*(10*u^2-9*u*v+9*v^2)-10*w^3) := by ring

theorem only_integral (u v : ℤ) (h : u*(10*u^2-9*u*v+9*v^2)=10) :
    u=1 ∧ (v=0 ∨ v=1) := by
  have f : 4*(10*u^2-9*u*v+9*v^2)=31*u^2+9*(2*v-u)^2 := by ring
  have hn : 0 ≤ 10*u^2-9*u*v+9*v^2 := by nlinarith [sq_nonneg u,sq_nonneg (2*v-u)]
  have hp : 0 < u := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg hn
    omega
  have val : 4*10=31*u^3+9*u*(2*v-u)^2 := by linear_combination 4*h.symm
  have hu : u=1 := by
    by_contra neq
    have big : 2 ≤ u := by omega
    have sq : 4 ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (by omega : 0 ≤ u+2)]
    have cb : 8 ≤ u^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr sq) (le_of_lt hp)]
    nlinarith [mul_nonneg (le_of_lt hp) (sq_nonneg (2*v-u))]
  refine ⟨hu,?_⟩
  subst u
  have z : v*(v-1)=0 := by nlinarith
  rcases mul_eq_zero.mp z with a|a
  · exact Or.inl a
  · exact Or.inr (by omega)

/-- Chord-and-tangent formulas for a short Weierstrass equation;
none denotes the identity and the result is the reflected third intersection. -/
def chordAdd {K : Type*} [Field K] [DecidableEq K] :
    Option (K × K) → Option (K × K) → Option (K × K)
  | none, q => q
  | p, none => p
  | some (x,y), some (s,t) =>
    if x=s ∧ y = -t then none else
    let slope := if x=s then 3*x^2/(2*y) else (t-y)/(s-x)
    let u := slope^2-x-s
    some (u,slope*(x-u)-y)

def mult {K : Type*} [Field K] [DecidableEq K] (p : Option (K × K)) :
    ℕ → Option (K × K)
  | 0 => none
  | k+1 => chordAdd (mult p k) p

abbrev T (K : Type*) [Field K] : Option (K × K) := some (10,-15)
abbrev S (K : Type*) [Field K] : Option (K × K) := some (20,85)

theorem on_curve : (-15:ℤ)^2=10^3-775 ∧ (85:ℤ)^2=20^3-775 := by norm_num

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
local instance : Fact (Nat.Prime 317) := ⟨by decide⟩

theorem mod23 :
    mult (T (ZMod 23)) 12=none ∧ mult (S (ZMod 23)) 12=some (9,0) := by decide +kernel

theorem mod29 :
    mult (T (ZMod 29)) 15=some (27,0) ∧ mult (S (ZMod 29)) 15=none := by decide +kernel

theorem mod317 : mult (T (ZMod 317)) 6=some (162,10) := by decide +kernel

theorem small_multiples :
    mult (T ℚ) 2=some (80,715) ∧
      ((mult (T ℚ) 3).map Prod.fst)=some (919/49) := by decide +kernel

theorem no_two_torsion_integer : ∀ a : ℤ, a^3 ≠ 775 := by
  intro a h
  have h' : (a : ZMod 7)^3 = (775:ZMod 7) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod 7)) h
  exact (show ∀ x : ZMod 7, x^3 ≠ 775 by decide) _ h'

theorem exact37 :
    mult (T (ZMod 37)) 49=none ∧ mult (T (ZMod 37)) 7≠none ∧
      mult (T (ZMod 37)) 2=some (6,12) ∧ (12+15 : ZMod 37)/30=12 := by decide +kernel

theorem restricted_reducible (u v : ℤ) :
    u*(10*u^2-9*u*(12*u+37*v)+9*(12*u+37*v)^2)
      = 1198*u^3+7659*u^2*v+12321*u*v^2 := by ring

theorem no_restricted_reducible (u v : ℤ) :
    1198*u^3+7659*u^2*v+12321*u*v^2≠10 := by
  rw [← restricted_reducible]
  intro h
  obtain ⟨hu,hv⟩ := only_integral _ _ h
  omega

/-- Over F₁₀₁ let b=19, k=92 and z=y-b*x. The projective Weierstrass
coordinates are (k*w,k*(6*b²*x+3*b*z),z). -/
theorem transform101 (x y w : ZMod 101) :
    let b : ZMod 101 := 19
    let k : ZMod 101 := 92
    let z := y-b*x
    (k*(6*b^2*x+3*b*z))^2*z - (k*w)^3 + 3*b^2*k^2*z^3 =
      12*b^2*k^2*(9*x^3+y^3-10*w^3) := by
  dsimp
  ring_nf
  rw [show (251492423232 : ZMod 101) = -329994432 by decide,
    show (778688 : ZMod 101) = 366660480 by decide]
  ring

theorem finite101 :
    let b : ZMod 101 := 19
    let k : ZMod 101 := 92
    let P : Option (ZMod 101 × ZMod 101) := some (51,65)
    b^3= -9 ∧ k=120*b^2 ∧
    k/(1-b)=51 ∧ k*(6*b^2/(1-b)+3*b)=65 ∧
    mult P 51=none ∧ mult P 3≠none ∧ mult P 7=some (98,25) ∧
    1/((25/k-3*b)/(6*b^2))+b=71 := by decide +kernel

/-- The remaining diagonal equation when the v-coefficient vector of a
putative saturated representation is (m,-m,l). -/
theorem cancelled_direction {R : Type*} [CommRing R]
    (a b c l m t : R) (hs : a+b=t*l^2) (hd : l*(a-b)=m*(2*c-t*m^2)) :
    4*(a^3+b^3+(c-t*m^2)^3-c^3)=t^3*(l^6-m^6) := by
  calc
    _ = (a+b)^3+3*(a+b)*(a-b)^2+4*((c-t*m^2)^3-c^3) := by ring
    _ = (t*l^2)^3+3*t*(l*(a-b))^2+4*((c-t*m^2)^3-c^3) := by rw [hs]; ring
    _ = _ := by rw [hd]; ring

#print axioms cancelled_direction
#print axioms exact37
#print axioms no_restricted_reducible
#print axioms transform101
#print axioms finite101

#print axioms only_integral
#print axioms projective_transform
#print axioms mod23
#print axioms mod29
#print axioms mod317
#print axioms small_multiples
#print axioms no_two_torsion_integer
end ThreeCubesResearch.FixedPlaneCoprimeCoset
