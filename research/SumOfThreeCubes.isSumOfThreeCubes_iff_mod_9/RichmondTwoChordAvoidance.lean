import CubicPath
import Mathlib.Tactic.ComputeDegree

/-! Two fixed orientations of Richmond's family suffice at every prime above three. -/
namespace ThreeCubesResearch.RichmondTwoChordAvoidance

open Polynomial
open ThreeCubesResearch.CubicPath

variable {R : Type*} [CommRing R]

def ell (x y z u : R) :=
  (z^2-x^2)*u^3-3*y^2*u^2+3*(x^2+y^2)*u+(z^2-x^2)

theorem coefficient_polar (x y z u : R) :
    x^2*(3*u-1-u^3)+y^2*(3*u*(1-u))+z^2*(u^3+1)=ell x y z u := by
  unfold ell; ring

def good {p : ℕ} (k x y z : ZMod p) := ∃ s : ZMod p, s≠0 ∧
  let u := k*s^3
  u^2-u+1≠0 ∧ (ell x y z u≠0 ∨ ell y x z u≠0)

private instance {p : ℕ} [NeZero p] (k x y z : ZMod p) : Decidable (good k x y z) :=
  inferInstanceAs (Decidable (∃ _s : ZMod p, _))

private def smallStatement (p : ℕ) [NeZero p] := ∀ (k y z : ZMod p),
    (1+y^3+z^3=0 → good k 1 y z) ∧ (1+z^3=0 → good k 0 1 z)

section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
private theorem five : smallStatement 5 := by unfold smallStatement; decide +kernel
private theorem seven : smallStatement 7 := by unfold smallStatement; decide +kernel
private theorem eleven : smallStatement 11 := by unfold smallStatement; decide +kernel
private theorem thirteen : smallStatement 13 := by unfold smallStatement; decide +kernel
end

private theorem finite_tables {p : ℕ} [NeZero p] (size : p=5 ∨ p=7 ∨ p=11 ∨ p=13) :
    smallStatement p := by
  rcases size with rfl|rfl|rfl|rfl <;> first | exact five | exact seven | exact eleven | exact thirteen

private theorem scale_good {p : ℕ} [Fact p.Prime] {x y z a k : ZMod p}
    (h : good k x y z) (ha : a≠0) : good k (a*x) (a*y) (a*z) := by
  obtain ⟨s,hs,hd,hp⟩ := h
  refine ⟨s,hs,hd,?_⟩
  have property (b c : ZMod p) :
      ell (a*b) (a*c) (a*z) (k*s^3)=a^2*ell b c z (k*s^3) := by unfold ell; ring
  dsimp
  rw [property,property]
  exact hp.imp (mul_ne_zero (pow_ne_zero 2 ha)) (mul_ne_zero (pow_ne_zero 2 ha))

private theorem large {p : ℕ} [Fact p.Prime] (hp : 17≤p) (k x y z : ZMod p)
    (hk : k≠0) (nonzero : x≠0 ∨ y≠0 ∨ z≠0) : good k x y z := by
  classical
  have three : (3:ZMod p)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p))
    ((CharP.cast_eq_zero_iff _ p 3).1 h)
  let L : (ZMod p)[X] := C ((z^2-x^2)*k^3)*X^9-C (3*y^2*k^2)*X^6+
    C (3*(x^2+y^2)*k)*X^3+C (z^2-x^2)
  have lne : L≠0 := by
    intro h
    have a0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) h
    have a6 := congrArg (fun f : (ZMod p)[X] => f.coeff 6) h
    have a3 := congrArg (fun f : (ZMod p)[X] => f.coeff 3) h
    simp only [L,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_zero] at a0 a6 a3
    norm_num at a0 a6 a3
    simp_all
  let D : (ZMod p)[X] := C (k^2)*X^6-C k*X^3+1
  have dne : D≠0 := by
    intro h
    have := congrArg (fun f : (ZMod p)[X] => f.eval 0) h
    simp [D] at this
  let f : (ZMod p)[X] := X*D*L
  have fne : f≠0 := mul_ne_zero (mul_ne_zero X_ne_zero dne) lne
  have deg : f.natDegree≤16 := by unfold f D L; compute_degree
  obtain ⟨s,hs⟩ := f.exists_eval_ne_zero_of_natDegree_lt_card fne (by
    rw [Cardinal.mk_fintype,ZMod.card]; exact_mod_cast (show f.natDegree<p by omega))
  have he : f.eval s=s*((k*s^3)^2-k*s^3+1)*ell x y z (k*s^3) := by
    simp [f,D,L,ell]; ring
  rw [he] at hs
  exact ⟨s,left_ne_zero_of_mul (left_ne_zero_of_mul hs),right_ne_zero_of_mul (left_ne_zero_of_mul hs),
    Or.inl (right_ne_zero_of_mul hs)⟩

private theorem at_zero {p : ℕ} [Fact p.Prime] (h3 : (3:ZMod p)≠0) (x y z : ZMod p)
    (curve : x^3+y^3+z^3=0) (nonzero : x≠0 ∨ y≠0 ∨ z≠0) : good 0 x y z := by
  refine ⟨1,one_ne_zero,by simp,?_⟩
  dsimp
  simp only [zero_mul]
  have hpolar (a b c : ZMod p) : ell a b c 0=c^2-a^2 := by unfold ell; ring
  rw [hpolar,hpolar]
  by_contra! bad
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp bad.1).symm with h|h <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp bad.2).symm with j|j <;> rw [h,j] at curve nonzero <;>
    first
    | have eq : (3:ZMod p)*z^3=0 := by linear_combination curve
      have hz := (mul_eq_zero.mp eq).resolve_left h3
      simp_all
    | have eq : z^3=0 := by first | linear_combination curve | linear_combination -curve
      simp_all

theorem all_primes {p : ℕ} [Fact p.Prime] (hp : 5≤p) (k x y z : ZMod p)
    (curve : x^3+y^3+z^3=0) (nonzero : x≠0 ∨ y≠0 ∨ z≠0) : good k x y z := by
  by_cases largep : 17≤p
  · by_cases hk : k=0
    · subst k
      exact at_zero (fun h => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p))
        ((CharP.cast_eq_zero_iff _ p 3).1 h)) x y z curve nonzero
    exact large largep k x y z hk nonzero
  have prime : p.Prime := Fact.out
  have sm : p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by interval_cases p <;> norm_num at *
  by_cases hx : x=0
  · subst x
    have hy : y≠0 := by intro h; simp_all
    have h : 1+(z/y)^3=0 := by field_simp; simpa using curve
    have sol := scale_good ((finite_tables sm k 0 (z/y)).2 h) hy
    simpa [show y*(z/y)=z by field_simp] using sol
  have h : 1+(y/x)^3+(z/x)^3=0 := by field_simp; linear_combination curve
  have sol := scale_good ((finite_tables sm k (y/x) (z/x)).1 h) hx
  simpa [show x*(y/x)=y by field_simp,show x*(z/x)=z by field_simp] using sol

def projective (n u v : R) : Point R :=
  let a := n*v^3
  let b := 9*u^3
  ![u*(3*a*b^2-b^3-a^3),u*(3*a*b*(b-a)),u*(a^3+b^3),v*b*(a^2-a*b+b^2)]

theorem projective_on (n u v : R) : On n (projective n u v) := by
  simp [On,projective]; ring

theorem flex_limit (n u : R) (P : Point R) :
    chord n P (projective n u 0)=
      scale (3^12*u^20*(P 0+P 2)) ![P 2,P 1,P 0,P 3] := by
  funext i
  fin_cases i <;> simp [chord,projective,mix,scale] <;> ring

theorem bad_symmetric {K : Type*} [Field K] (n x y c d : K)
    (hx : x≠0) (hc : c≠0) (two : (2:K)≠0) :
    let P : Point K := ![x,y,x,0]
    let B : Point K := ![-c,0,c,d]
    (chord n P B) 3=0 ∧ (chord n P B) 0≠0 := by
  dsimp [chord,mix]
  constructor
  · ring
  · have h : (2:K)*c^2*x^2≠0 := mul_ne_zero (mul_ne_zero two (pow_ne_zero 2 hc)) (pow_ne_zero 2 hx)
    convert h using 1
    ring

theorem tangent_seeds :
    let check := fun {p : ℕ} (b c v w t : ZMod p) =>
      1+b^3+c^3=0 ∧ v^3+w^3+t^3=0 ∧ v+b^2*w+c^2*t=0 ∧ v^2+b*w^2+c*t^2≠0
    check (6:ZMod 11) 9 4 1 1 ∧ check (5:ZMod 23) 13 1 7 1 ∧
      check (7:ZMod 47) 36 1 1 26 := by decide +kernel

end ThreeCubesResearch.RichmondTwoChordAvoidance
