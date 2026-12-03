import TranslatedChordLevels
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp

/-! Trace of a cube for the individual cyclic cubic field twists. -/
namespace ThreeCubesResearch.CyclicFieldCubeTrace

theorem newton_cube {R : Type*} [CommRing R] (a b c : R) :
    a^3+b^3+c^3=(a+b+c)^3-3*(a+b+c)*(a*b+b*c+c*a)+3*(a*b*c) := by ring

theorem centered_trace {R : Type*} [CommRing R] (a b c m : R) (h : a+b+c=0) :
    (m+a)^3+(m+b)^3+(m+c)^3 =
      3*(m^3-2*m*(a*b+b*c+c*a)+a*b*c) := by
  linear_combination (3*m^2+3*m*(a+b+c)+(a+b+c)^2-3*(a*b+b*c+c*a))*h

theorem ramified_trace_congruence (a b c k : ℤ)
    (h : 3*k=(3*a)^3-3*(3*a)*(3*b)+3*c) : 9 ∣ k-c := by
  have he : 3*k=3*(9*a^3-9*a*b+c) := by rw [h]; ring
  have h' : k=9*a^3-9*a*b+c := by omega
  use a^3-a*b
  rw [h']
  ring

theorem inert_three_shift {R : Type*} [CommRing R] (a t : R) :
    (a+3*t)^3-a^3=9*(a^2*t+3*a*t^2+3*t^3) := by ring

theorem cubic_discriminant {R : Type*} [CommRing R] (a b : R) :
    let c := -a-b
    ((a-b)*(b-c)*(c-a))^2=4*(-(a*b+b*c+c*a))^3-27*(a*b*c)^2 := by
  dsimp
  ring

theorem trace_zero_mordell {R : Type*} [CommRing R] (u k d : R) (ht : d^2=4*u^3-27*k^2) :
    (4*d)^2=(4*u)^3-432*k^2 := by linear_combination 16*ht

theorem shanks_difference {R : Type*} [CommRing R] (t : R) :
    (t^2*(t+3)^2+4*(t+3)^3-4*t^3-27-18*t*(t+3)) = (t^2+3*t+9)^2 := by ring

def normPair {R : Type*} [CommRing R] (a b : R) : R := a^2-a*b+b^2

theorem pair_discriminant {R : Type*} [CommRing R] (a b : R) :
    4*(3*normPair a b)^3-27*(a^3+b^3)^2=(9*(a-b)*normPair a b)^2 := by
  unfold normPair
  ring

theorem recover_pair {K : Type*} [Field K] [CharZero K] (u d k : K)
    (hu : u≠0) (ht : d^2=4*u^3-27*k^2) :
    ((9*k+d)/(6*u))^3+((9*k-d)/(6*u))^3=k ∧
    3*normPair ((9*k+d)/(6*u)) ((9*k-d)/(6*u))=u := by
  unfold normPair
  constructor
  · field_simp
    linear_combination 54*k*ht
  · field_simp
    linear_combination 9*ht

theorem parity_test : ∀ x : ZMod 2, x^3-x-1≠0 := by decide +kernel

def quadraticFactor {R : Type*} [CommRing R] (t : R) : R := 27*t^2-9*t+1

theorem exact_denominator_three_family {R : Type*} [CommRing R] (t : R) :
    1+(9*t-1)^3=27*(t*quadraticFactor t) ∧
    4*(quadraticFactor t)^3-27*(t*quadraticFactor t)^2=((2-9*t)*quadraticFactor t)^2 := by
  unfold quadraticFactor
  constructor <;> ring

theorem auxiliary_level_five (t : ℤ) (h : t%18=5) :
    (t*quadraticFactor t)%9=5 ∧ (t*quadraticFactor t)%2=1 := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, t=18*a+5 := ⟨t/18,by omega⟩
  subst t
  have e : (18*a+5)*quadraticFactor (18*a+5) =
      18*(8748*a^3+7128*a^2+1936*a+175)+5 := by
    unfold quadraticFactor
    ring
  rw [e]
  omega

#print axioms pair_discriminant
#print axioms recover_pair
#print axioms parity_test
#print axioms exact_denominator_three_family
#print axioms auxiliary_level_five

def projectiveMinor : Fin 6 → Fin 6 → ℤ := ![
  ![2,1,1,1,2,0],
  ![-2,-2,-1,-1,-1,0],
  ![-1,0,-1,0,-1,0],
  ![0,0,0,-1,0,1],
  ![-1,-1,-2,0,0,0],
  ![1,0,0,0,1,1]]

def minorInverse : Fin 6 → Fin 6 → ℤ := ![
  ![-3,-2,-3,-1,1,1],
  ![1,0,1,1,0,-1],
  ![1,1,1,0,-1,0],
  ![1,1,2,-1,-1,1],
  ![2,1,1,1,0,-1],
  ![1,1,2,0,-1,1]]

theorem minor_inverse : ∀ i j : Fin 6,
    (∑ k : Fin 6, projectiveMinor i k * minorInverse k j) = (if i=j then 1 else 0) := by
  decide +kernel

#print axioms minor_inverse
#print axioms newton_cube
#print axioms centered_trace
#print axioms ramified_trace_congruence
#print axioms inert_three_shift
#print axioms cubic_discriminant
#print axioms trace_zero_mordell
#print axioms shanks_difference
end ThreeCubesResearch.CyclicFieldCubeTrace
