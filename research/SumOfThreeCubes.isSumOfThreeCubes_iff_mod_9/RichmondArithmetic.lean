import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ThreeCubesResearch.RichmondArithmetic

def H {K : Type*} [CommRing K] (k s : K) := s^6-k*s^3+k^2

def coord {K : Type*} [CommRing K] (d k s : K) : K×K×K×K :=
  ((s^3+k)*H k s,3*k*s^6-s^9-k^3,3*k*s^3*(s^3-k),d*s^2*H k s)

/-- At primes dividing the norm factor all three sums of numerator pairs
are units. This keeps the initial chord scale primitive there. -/
theorem norm_factor_fiber {K : Type*} [Field K] {k s : K} (h3 : (3:K)≠0)
    (hk : k≠0) (hs : s≠0) (hh : H k s=0) (d : K) :
    let (a,b,c,D) := coord d k s
    a=0 ∧ D=0 ∧ b≠0 ∧ c≠0 ∧ a+b≠0 ∧ a+c≠0 ∧ b+c≠0 := by
  have hh0 := hh
  unfold H at hh
  have hs9 : s^9= -k^3 := by linear_combination (s^3+k)*hh
  have b : 3*k*s^6-s^9-k^3=3*k*s^6 := by rw [hs9]; ring
  have c : 3*k*s^3*(s^3-k)= -3*k^3 := by linear_combination 3*k*hh
  have r : s^3≠2*k := by
    intro e
    have bad : 3*k^2=0 := by linear_combination hh-(s^3+k)*e
    exact (mul_ne_zero h3 (pow_ne_zero _ hk)) bad
  have bc : 3*k*s^6+-3*k^3=3*k^2*(s^3-2*k) := by linear_combination 3*k*hh
  simp only [coord,hh0,mul_zero,zero_add,b,c,bc,true_and]
  exact ⟨mul_ne_zero (mul_ne_zero h3 hk) (pow_ne_zero _ hs),
    mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ hk),
    mul_ne_zero (mul_ne_zero h3 hk) (pow_ne_zero _ hs),
    mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ hk),
    mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ hk)) (sub_ne_zero.mpr r)⟩

theorem zero_scale {K : Type*} [CommRing K] (d k : K) :
    coord d k 0=(k^3,-k^3,0,0) := by
  simp [coord,H]; ring

theorem zero_parameter {K : Type*} [CommRing K] (d s : K) :
    coord d 0 s=(s^9,-s^9,0,d*s^8) := by
  simp [coord,H]; constructor <;> ring

/-- Away from characteristic 3 every Richmond point with (k,s) not both
zero is primitive when d is a unit. -/
theorem nonzero_reduction {K : Type*} [Field K] {d k s : K} (h3 : (3:K)≠0) (hd : d≠0)
    (hc : k≠0 ∨ s≠0) :
    let (a,b,c,D) := coord d k s
    a≠0 ∨ b≠0 ∨ c≠0 ∨ D≠0 := by
  by_cases hs : s=0
  · subst s
    rw [zero_scale]
    exact Or.inl (pow_ne_zero _ (hc.resolve_right (by simp)))
  by_cases hk : k=0
  · subst k
    rw [zero_parameter]
    exact Or.inl (pow_ne_zero _ hs)
  by_cases hh : H k s=0
  · exact Or.inr (Or.inl (norm_factor_fiber h3 hk hs hh d).2.2.1)
  · exact Or.inr (Or.inr (Or.inr (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hs)) hh)))

#print axioms norm_factor_fiber
#print axioms nonzero_reduction
end ThreeCubesResearch.RichmondArithmetic
