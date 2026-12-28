import Dec26GUShanksLocal
import Dec26GUShanksCubic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! A two-factor test on the coefficients of a cyclic cubic. -/
namespace ThreeCubesResearch.GUShanks

def Slice (n g r : ℤ) : Prop := ∃ x y : ℤ, x+y=g ∧ x^3+y^3+(g-r)^3=n

def D (g r l : ℤ) := l^2-3*middle g r l

def Factors (g r l : ℤ) : Prop := ∃ k h : ℤ, k*h=D g r l ∧ k+h=2*l-3*g

variable {n d g R L : ℤ}

theorem scaled (e : L*R*g=d^3*R^3+g^3+n) :
    value (d*g) (d^2*R) L=d^3*n := by
  unfold value
  linear_combination d^3*e

theorem delta (g d R L : ℤ) :
    (2*L-3*(d*g))^2-4*D (d*g) (d^2*R) L=3*d^2*J g (d*R) R L := by
  unfold J D middle
  ring

theorem original (e : L*R*g=d^3*R^3+g^3+n) :
    g*J g (d*R) R L=4*(n-(g-d*R)^3)-g^3 := by
  unfold J
  linear_combination 4*e

private theorem parity {q : ℤ} (e : J g (d*R) R L=3*q^2) : (2:ℤ)∣g-q := by
  have h := congrArg (fun a : ℤ => (a:ZMod 2)) e
  unfold J at h
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_ofNat] at h
  have ht : ∀ a b c l u : ZMod 2,
      4*c*l-3*(3*b^2+2*b*(a-b)+3*(a-b)^2)=3*u^2 → a-u=0 := by decide
  change (↑(2:ℕ):ℤ) ∣ g-q
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
  exact ht _ _ _ _ _ h

theorem slice_square (e : L*R*g=d^3*R^3+g^3+n) (ng : g≠0) :
    Slice n g (d*R) ↔ ∃ q : ℤ, J g (d*R) R L=3*q^2 := by
  constructor
  · rintro ⟨x,y,rfl,ht⟩
    refine ⟨x-y,?_⟩
    apply mul_left_cancel₀ ng
    linear_combination original e-4*ht
  rintro ⟨q,h⟩
  obtain ⟨y,hy⟩ := parity h
  refine ⟨y+q,y,by omega,?_⟩
  have h1 := original e
  rw [h,show g=y+q+y by omega] at h1
  rw [show g=y+q+y by omega]
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  linear_combination h1

theorem factors_iff (e : L*R*g=d^3*R^3+g^3+n) (ng : g≠0) (nd : d≠0) :
    Slice n g (d*R) ↔ Factors (d*g) (d^2*R) L := by
  constructor
  · rintro ⟨x,y,h,ht⟩
    have hs : J g (d*R) R L=3*(x-y)^2 := by
      subst g
      apply mul_left_cancel₀ ng
      linear_combination original e-4*ht
    refine ⟨L-3*d*x,L-3*d*y,?_,by linear_combination -3*d*h⟩
    have hd := delta g d R L
    rw [hs,←h] at hd
    rw [←h]
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination hd
  rintro ⟨k,l,hp,hs⟩
  have hd : (k-l)^2=3*d^2*J g (d*R) R L := by
    rw [←delta,←hs,←hp]
    ring
  have dv : d^2∣(k-l)^2 := ⟨3*J g (d*R) R L,by linear_combination hd⟩
  obtain ⟨a,ha⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp dv
  have eq : a^2=3*J g (d*R) R L := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nd)
    rw [ha] at hd
    linear_combination hd
  have d3 : (3:ℤ)∣a := by
    change (↑(3:ℕ):ℤ) ∣ a
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hh := congrArg (fun m : ℤ => (m:ZMod 3)) eq
    push_cast at hh
    exact (show ∀ a b : ZMod 3, a^2=3*b → a=0 by decide) _ _ hh
  obtain ⟨q,rfl⟩ := d3
  exact (slice_square e ng).mpr ⟨q,by nlinarith⟩

#print axioms scaled
#print axioms delta
#print axioms slice_square
#print axioms factors_iff
end ThreeCubesResearch.GUShanks
