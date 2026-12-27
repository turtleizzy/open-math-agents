import Dec27IDDivisorPairs
import Dec27CubicPellForm

/-! A transfer identity for all vectors in the lattice attached to one row factor. -/

namespace ThreeCubesResearch.FactorLattice
open ID.Divisor ReciprocalPlane

def A (s z x : ℤ) := s*(x-z)+z^2
def B (s z x : ℤ) := (s-x)^2+z^2-x^2

def vec (s z x p q a b : ℤ) : Prop :=
  a=p*A s z x+q*B s z x ∧ b=p*z+q*(s-2*z)

def diff (s z x p q : ℤ) := q*(x+z)-p*(s-x)
def mark (p q : ℤ) := 3*q*(p^2-p*q+q^2)
def coeff (s z x p q : ℤ) :=
  p^3*(x^2-x*z+z^2)+3*p^2*q*(s-x)^2-3*p*q^2*(s-x)*(x+z)+q^3*(x+z)^2

variable {n s z x p q a b : ℤ}

theorem det (s z x : ℤ) :
    (s-2*z)*A s z x-z*B s z x=row s z x := by
  unfold A B row
  ring

theorem vec.inverse (v : vec s z x p q a b) :
    row s z x*p=(s-2*z)*a-B s z x*b ∧
    row s z x*q=A s z x*b-z*a := by
  rw [v.1,v.2,←det]
  constructor <;> ring

theorem vec.root (v : vec s z x p q a b) :
    s*a-Q s z*b=(p-2*q)*row s z x := by
  rw [v.1,v.2]
  unfold A B Q row
  ring

theorem lattice (hs : s≠0) (hc : IsCoprime s (3*z)) :
    row s z x ∣ s*a-Q s z*b ↔ ∃ p q, vec s z x p q a b := by
  constructor
  · rintro ⟨m,hm⟩
    have hco : IsCoprime s (row s z x) := by
      have h := ID.Divisor.coprime hc (residue s z x)
      rw [factor_row] at h
      exact h.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
    obtain ⟨q,hq⟩ := hco.dvd_of_dvd_mul_left (show s ∣ row s z x*(b-m*z) by
      refine ⟨A s z x*b-z*a,?_⟩
      unfold Q row at hm
      unfold A row
      linear_combination z*hm)
    refine ⟨m+2*q,q,?_⟩
    constructor
    · apply mul_left_cancel₀ hs
      unfold row Q at hm
      unfold A B
      linear_combination hm+(s^2-2*s*z+3*z^2)*hq
    · linear_combination hq
  · rintro ⟨p,q,h⟩
    exact ⟨p-2*q,by rw [h.root,mul_comm]⟩

theorem transfer (v : vec s z x p q a b) (h : x^3+(s-x)^3+z^3=n) :
    a^3-n*b^3=row s z x*(s*coeff s z x p q-n*mark p q) := by
  rw [v.1,v.2,←h]
  unfold row A B mark coeff
  ring

theorem other_row (h : x^3+(s-x)^3+z^3=n) (p q : ℤ) :
    (x+z)*coeff s z x p q=diff s z x p q^3+n*p^3 := by
  rw [←h]
  unfold coeff diff
  ring

theorem coeff_ne (v : vec s z x p q a b) (h : x^3+(s-x)^3+z^3=n)
    (hn : Noncube n) (hv : a≠0 ∨ b≠0) : coeff s z x p q≠0 := by
  intro h0
  have he := other_row h p q
  rw [h0,mul_zero] at he
  have hp : p=0 := hn.homogeneous (y:= -diff s z x p q) (by linear_combination -he)
  have hu : x+z≠0 := fun h1 => hn (s-x) (by rw [←h,eq_neg_of_add_eq_zero_left h1]; ring)
  subst p
  have hq : q=0 := by
    by_contra e
    apply (mul_ne_zero (pow_ne_zero 3 e) (pow_ne_zero 2 hu))
    unfold coeff at h0
    linear_combination h0
  simp [v.1,v.2,hq] at hv

#print axioms lattice
#print axioms transfer
#print axioms coeff_ne

end ThreeCubesResearch.FactorLattice
