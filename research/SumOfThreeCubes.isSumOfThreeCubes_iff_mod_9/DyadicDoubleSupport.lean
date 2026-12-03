import DyadicIntegralFermatDescent
import InertPrimeCancellation
import RadialInertDivision

/-! Doubling identities, denominator-support growth and the residue calculation
for numerators in the long-index theorem of Everest–Phuksuwan–Stevens. -/
namespace ThreeCubesResearch.DyadicDoubleSupport

def phi (a b : ℤ) := a^2+a*b+b^2

def quartic (a b : ℤ) := a^4+2*a^3*b+2*a*b^3+b^4

theorem doubling_identities (a b : ℤ) :
    (a*(a^3+2*b^3))^3+(-b*(2*a^3+b^3))^3=(a^3+b^3)*(a^3-b^3)^3 ∧
    a^3-b^3=(a-b)*phi a b ∧
    a*(a^3+2*b^3)-(-b*(2*a^3+b^3))=quartic a b := by
  unfold phi quartic
  constructor
  · ring
  · constructor <;> ring

theorem small_norm_bounds {a b : ℤ} (h : phi a b ≤ 3) :
    -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by
  unfold phi at h
  have A : 3*a^2≤12 := by nlinarith [sq_nonneg (2*b+a)]
  have B : 3*b^2≤12 := by nlinarith [sq_nonneg (2*a+b)]
  constructor
  · by_contra! g; nlinarith [sq_nonneg (a+3)]
  constructor
  · by_contra! g; nlinarith [sq_nonneg (a-3)]
  constructor
  · by_contra! g; nlinarith [sq_nonneg (b+3)]
  · by_contra! g; nlinarith [sq_nonneg (b-3)]

theorem exceptional_norm {a b : ℤ} (h : phi a b ≤ 3) (hm : 1<a^3+b^3)
    (oddSum : (a^3+b^3)%2=1) : (a=2 ∧ b= -1) ∨ (a= -1 ∧ b=2) := by
  obtain ⟨la,ua,lb,ub⟩ := small_norm_bounds h
  interval_cases a <;> interval_cases b <;> norm_num [phi] at *

theorem two_step_growth (C : ℕ → ℕ) (one : ∀ i, C i+1≤C (i+1))
    (two : ∀ i, C i+3≤C (i+2)) (j : ℕ) :
    C 0+3*j≤C (2*j) ∧ C 0+3*j+1≤C (2*j+1) := by
  induction j with
  | zero => simpa using one 0
  | succ j ih =>
    have a := two (2*j)
    have b := one (2*(j+1))
    have e : 2*(j+1)=2*j+2 := by omega
    rw [← e] at a
    omega

theorem sharp_growth (C : ℕ → ℕ) (one : C 0+1≤C 1)
    (two : ∀ i, C (i+1)+2≤C (i+2)) (j : ℕ) : C 0+2*j+1≤C (j+1) := by
  induction j with
  | zero => simpa using one
  | succ j ih =>
    change C 0+2*(j+1)+1≤C (j+2)
    have := two j
    omega

/-- The abscissa numerator at an inert prime of good reduction cannot vanish.
This applies to the prime in section 4 of Everest–Phuksuwan–Stevens. -/
theorem inert_abscissa {p : ℕ} [Fact p.Prime] (inert : p%3=2) (large : 3<p)
    (X Y M : ZMod p) (unit : M≠0) (curve : Y^2=X^3-432*M^2) : X≠0 := by
  intro zero
  subst X
  have h₂ : (2 : ZMod p)≠0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<2) (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h₃ : (3 : ZMod p)≠0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<3) large) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have den : (12:ZMod p)≠0 := by rw [show (12:ZMod p)=2^2*3 by norm_num]; exact mul_ne_zero (pow_ne_zero _ h₂) h₃
  apply RadialInertDivision.no_sqrt_neg_three (InertPrimeCancellation.cube_bijective inert).1 h₂ h₃ (Y/(12*M))
  field_simp
  linear_combination curve

theorem eighth_mark :
    (2596383146704:ℤ)^3+(-2452184545855)^3=7*733037580903^3 ∧
    (733037580903:ℕ)=3*61*2521*1588921 ∧
    (2596383146704:ℤ)%32=16 ∧
    (Nat.Prime 3 ∧ Nat.Prime 61 ∧ Nat.Prime 2521 ∧ Nat.Prime 1588921) := by
  norm_num

/-- A pole surviving at odd inert primes of the rational half forces a large
cube part in the original fiber. Here d³ is known to divide the pair sum. -/
theorem surviving_inert_size {a b d c : ℤ} (dpos : 0<d) (nz : a+b≠0)
    (sumDvd : d^3∣a+b) (normBound : phi a b≤3*c) : d^6≤4*c := by
  obtain ⟨t,ht⟩ := sumDvd
  have tn : t≠0 := fun h => nz (by simpa [h] using ht)
  have positiveSquare : (0:ℤ)<t^2 := sq_pos_of_ne_zero tn
  have small : (1:ℤ)≤t^2 := by omega
  have z : 0≤d^6*(t^2-1) := mul_nonneg (by positivity) (by omega)
  have hs : (a+b)^2=(d^6)*t^2 := by rw [ht]; ring
  unfold phi at normBound
  nlinarith [sq_nonneg (a-b)]

theorem inert_17_mark :
    (9889:ℤ)^3+14676^3+(-16099)^3=17^3*(27*(-335054)) ∧
    9889^3+(14676:ℤ)^3=17^3*(1115*91^3) ∧
    (1001:ℤ)^3+(-546)^3+(-947)^3=27*(-335054) ∧
    (17:ℕ)^6>4*91 ∧ (14676:ℤ)%4=0 := by norm_num

end ThreeCubesResearch.DyadicDoubleSupport
#print axioms ThreeCubesResearch.DyadicDoubleSupport.doubling_identities
#print axioms ThreeCubesResearch.DyadicDoubleSupport.small_norm_bounds
#print axioms ThreeCubesResearch.DyadicDoubleSupport.exceptional_norm
#print axioms ThreeCubesResearch.DyadicDoubleSupport.two_step_growth
#print axioms ThreeCubesResearch.DyadicDoubleSupport.sharp_growth
#print axioms ThreeCubesResearch.DyadicDoubleSupport.inert_abscissa
#print axioms ThreeCubesResearch.DyadicDoubleSupport.eighth_mark
#print axioms ThreeCubesResearch.DyadicDoubleSupport.surviving_inert_size
#print axioms ThreeCubesResearch.DyadicDoubleSupport.inert_17_mark
