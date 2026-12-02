module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Infinitesimal deformations of a polynomial section through a fixed initial
point are parallel to the weighted Euler derivative of the section. -/

namespace ThreeCubesResearch.PolynomialSectionRigidity
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
local notation "R" => Polynomial K

/-- Infinitesimal motion induced by scaling the parameter and the cube roots. -/
public noncomputable def euler (f : R) : R := 3*(X*f.derivative)-f

private theorem euler_bound (f : R) : (euler f).natDegree ≤ f.natDegree := by
  by_cases h : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h]
    simp [euler]
  unfold euler
  apply (natDegree_sub_le _ _).trans (max_le _ le_rfl)
  calc
    _ = (C (3:K)*(X*f.derivative)).natDegree := by rw [map_ofNat]
    _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ X.natDegree+f.derivative.natDegree := natDegree_mul_le
    _ ≤ f.natDegree := by
      have hh := natDegree_derivative_lt h
      simp only [natDegree_X]
      omega

private theorem euler_tangent {f g h : R} (he : f^3+g^3+h^3=X) :
    f^2*euler f+g^2*euler g+h^2*euler h=0 := by
  have hd := congrArg (fun p : R => p.derivative) he
  simp only [map_add,derivative_pow,derivative_X] at hd
  norm_num at hd
  rw [map_ofNat] at hd
  unfold euler
  linear_combination X*hd-he

private theorem normal {f g h a b c : R} (he : f^3+g^3+h^3=X)
    (ht : f^2*a+g^2*b+h^2*c=0) :
    X*(a*euler g-b*euler f) = h^2*
      (f*(b*euler h-c*euler g)+g*(c*euler f-a*euler h)+h*(a*euler g-b*euler f)) := by
  rw [← he]
  linear_combination (f*euler g-g*euler f)*ht+(g*a-f*b)*(euler_tangent he)

private theorem minor_bound {d : ℕ} {f g a b : R}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (ha : a.natDegree < d) (hb : b.natDegree < d) :
    (a*euler g-b*euler f).natDegree < 2*d := by
  have h1 := natDegree_mul_le (p:=a) (q:=euler g)
  have h2 := natDegree_mul_le (p:=b) (q:=euler f)
  have h3 := natDegree_sub_le (a*euler g) (b*euler f)
  have h4 := euler_bound f
  have h5 := euler_bound g
  omega

private theorem low {d : ℕ} {p m c : R} (hp : p.natDegree = d) (hd : 0 < d)
    (hm : m.natDegree < 2*d) (hc : c≠0) (he : X*m=p^2*c) : c.natDegree=0 := by
  have hp' : p≠0 := by rintro rfl; simp at hp; omega
  have hm' : m≠0 := by
    rintro rfl
    exact (mul_ne_zero (pow_ne_zero 2 hp') hc) (by simpa only [mul_zero] using he.symm)
  have hh := congrArg natDegree he
  rw [natDegree_X_mul hm',natDegree_mul (pow_ne_zero _ hp') hc,natDegree_pow,hp] at hh
  omega

private theorem vanish {f g h a b c : R} (he : f^3+g^3+h^3=X)
    (ht : f^2*a+g^2*b+h^2*c=0) (d : ℕ) (hd : 0<d)
    (hf : f.natDegree≤d) (hg : g.natDegree≤d) (hh : h.natDegree≤d)
    (hm : f.natDegree=d ∨ g.natDegree=d ∨ h.natDegree=d)
    (ha : a.natDegree<d) (hb : b.natDegree<d) (hc : c.natDegree<d)
    (h0 : f.eval 0≠0 ∨ g.eval 0≠0 ∨ h.eval 0≠0) :
    a*euler g=b*euler f ∧ b*euler h=c*euler g ∧ c*euler f=a*euler h := by
  let D := f*(b*euler h-c*euler g)+g*(c*euler f-a*euler h)+h*(a*euler g-b*euler f)
  have e1 : X*(b*euler h-c*euler g) = f^2*D := by
    dsimp [D]
    linear_combination normal (f:=g) (g:=h) (h:=f) (a:=b) (b:=c) (c:=a)
      (by linear_combination he) (by linear_combination ht)
  have e2 : X*(c*euler f-a*euler h) = g^2*D := by
    dsimp [D]
    linear_combination normal (f:=h) (g:=f) (h:=g) (a:=c) (b:=a) (c:=b)
      (by linear_combination he) (by linear_combination ht)
  have e3 : X*(a*euler g-b*euler f) = h^2*D := normal he ht
  have hD : D=0 := by
    by_contra hn
    have hz : D.natDegree=0 := by
      rcases hm with hm|hm|hm
      · exact low hm hd (minor_bound hg hh hb hc) hn e1
      · exact low hm hd (minor_bound hh hf hc ha) hn e2
      · exact low hm hd (minor_bound hf hg ha hb) hn e3
    have nz : D.eval 0≠0 := by
      intro ez
      apply hn
      rw [eq_C_of_natDegree_eq_zero hz,coeff_zero_eq_eval_zero,ez,map_zero]
    rcases h0 with h0|h0|h0
    · have eq := congrArg (eval 0) e1
      simp [h0,nz] at eq
    · have eq := congrArg (eval 0) e2
      simp [h0,nz] at eq
    · have eq := congrArg (eval 0) e3
      simp [h0,nz] at eq
  have endminor {m p : R} (eq : X*m=p^2*D) : m=0 :=
    (mul_eq_zero.mp (by simpa [hD] using eq : X*m=0)).resolve_left X_ne_zero
  exact ⟨sub_eq_zero.mp (endminor e3),sub_eq_zero.mp (endminor e1),sub_eq_zero.mp (endminor e2)⟩

private theorem factor {d : ℕ} (hd : 0<d) {a : R} (ha : a.natDegree ≤ d)
    (h0 : a.eval 0 = 0) : ∃ q : R, a=X*q ∧ q.natDegree<d := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero] : a.coeff 0=0)
  refine ⟨q,hq,?_⟩
  by_cases hz : q=0
  · simpa [hz] using hd
  rw [hq,natDegree_X_mul hz] at ha
  omega

/-- In a fixed degree, a deformation fixing the value at zero is everywhere
parallel to the weighted Euler derivative. The field may be a function field. -/
public theorem normalized_minors {f g h a b c : R} (he : f^3+g^3+h^3=X)
    (ht : f^2*a+g^2*b+h^2*c=0) (d : ℕ) (hd : 0<d)
    (hf : f.natDegree≤d) (hg : g.natDegree≤d) (hh : h.natDegree≤d)
    (hm : f.natDegree=d ∨ g.natDegree=d ∨ h.natDegree=d)
    (ha : a.natDegree≤d) (hb : b.natDegree≤d) (hc : c.natDegree≤d)
    (ha0 : a.eval 0=0) (hb0 : b.eval 0=0) (hc0 : c.eval 0=0)
    (h0 : f.eval 0≠0 ∨ g.eval 0≠0 ∨ h.eval 0≠0) :
    a*euler g=b*euler f ∧ b*euler h=c*euler g ∧ c*euler f=a*euler h := by
  obtain ⟨a',rfl,ha'⟩ := factor hd ha ha0
  obtain ⟨b',rfl,hb'⟩ := factor hd hb hb0
  obtain ⟨c',rfl,hc'⟩ := factor hd hc hc0
  have e : X*(f^2*a'+g^2*b'+h^2*c')=0 := by linear_combination ht
  obtain ⟨e1,e2,e3⟩ := vanish he ((mul_eq_zero.mp e).resolve_left X_ne_zero)
    d hd hf hg hh hm ha' hb' hc' h0
  exact ⟨by linear_combination X*e1,by linear_combination X*e2,by linear_combination X*e3⟩

/-- The quartic two-branch example exists over a cube-root extension. -/
public theorem quartic_contact {r : K} (hr : r^3=432) (t : K) :
    (t^4-3*r*t^2+3*r^2/2)^2*t-(t^3-2*r*t)^3+432*t^3=9*r^4*t/4 := by
  linear_combination -t^3*hr

end ThreeCubesResearch.PolynomialSectionRigidity
