module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Integer identities for halves of marks with prescribed composite denominator. -/
namespace ThreeCubesResearch.PrescribedDoubleDenominator

public def first (r s B h : ℤ) : ℤ := r*(2*s*B+h)
public def second (r s B : ℤ) : ℤ := 2*r*s*B
public def third (r s B h : ℤ) : ℤ := s*(2*r*B-h)
public def oldFirst (r s B : ℤ) : ℤ := 2*B*(r+s)^3
public def oldSecond (_r s B h : ℤ) : ℤ := -(2*s*B+h)*s^2
public def oldThird (r _s B h : ℤ) : ℤ := -(2*r*B-h)*r^2

/-- The cleared companion is the tangent double in complementary coordinates. -/
public theorem tangent (r s B h : ℤ) :
    oldFirst r s B*r*s=(r+s)*second r s B*(r+s)^2 ∧
    oldSecond r s B h*r*(r+s)= -(r+s)*first r s B h*s^2 ∧
    oldThird r s B h*s*(r+s)= -(r+s)*third r s B h*r^2 ∧
    first r s B h-second r s B=r*h ∧ second r s B-third r s B h=s*h := by
  unfold oldFirst oldSecond oldThird first second third
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

public theorem complementary (r s B h : ℤ) :
    oldFirst r s B+oldSecond r s B h+oldThird r s B h=
      (r+s)*(first r s B h+second r s B+third r s B h) ∧
    oldFirst r s B*oldSecond r s B h*oldThird r s B h=
      (r+s)^3*(first r s B h*second r s B*third r s B h) := by
  unfold oldFirst oldSecond oldThird first second third
  constructor <;> ring

private theorem cube_sum (S a b c : ℤ) (hs : a+b+c=2*S) :
    (S-a)^3+(S-b)^3+(S-c)^3=S^3-3*(a*b*c) := by
  have hc : c=2*S-a-b := by omega
  rw [hc]
  ring

/-- Subtracting each complementary coordinate from the same total
gives a pair of actual three-cube representations with denominators 1 and r+s. -/
public theorem level (r s B h S : ℤ)
    (hs : first r s B h+second r s B+third r s B h=2*S) :
    ((r+s)*S-oldFirst r s B)^3+((r+s)*S-oldSecond r s B h)^3+
      ((r+s)*S-oldThird r s B h)^3 =
    (r+s)^3*((S-first r s B h)^3+(S-second r s B)^3+(S-third r s B h)^3) := by
  obtain ⟨h₁,h₂⟩ := complementary r s B h
  have hs' : oldFirst r s B+oldSecond r s B h+oldThird r s B h=2*((r+s)*S) := by
    rw [h₁,hs]
    ring
  rw [cube_sum _ _ _ _ hs',cube_sum _ _ _ _ hs,h₂]
  ring

/-- Already the last old original coordinate has the full reduced denominator. -/
public theorem exact (r s B h S e : ℤ) (hr : IsCoprime (r+s) r)
    (ho : IsCoprime (r+s) (2*r*B-h)) :
    (r+s)∣e*((r+s)*S-oldThird r s B h) ↔ (r+s)∣e := by
  obtain ⟨a,b,bez⟩ := ho.mul_right (hr.pow_right (n:=2))
  have cop : IsCoprime (r+s) ((r+s)*S-oldThird r s B h) := by
    refine ⟨a-b*S,b,?_⟩
    unfold oldThird
    linear_combination bez
  exact ⟨cop.dvd_of_dvd_mul_right,fun z => dvd_mul_of_dvd_left z _⟩

/-- When all three source coordinates are equal modulo three the cubic
after division by three is an integer polynomial, with the indicated residue. -/
public theorem hard_level (L u v w : ℤ) :
    (L+3*u)^3+(L+3*v)^3+(L+3*w)^3 =
    3*(L^3+3*(L^2*(u+v+w)+3*L*(u^2+v^2+w^2)+3*(u^3+v^3+w^3))) := by ring

/-- At any denominator prime, reduction of the three tangent formulas forces
a coincident pair in the integral source. Here x,y,z are original coordinates. -/
public theorem collision {K : Type*} [Field K] (r s h x y z U V W : K)
    (old : ¬(U=0 ∧ V=0 ∧ W=0)) (dx : y-x=r*h) (dy : z-y=s*h)
    (a : U*r*s=0) (b : V*r*(r+s)=0) (c : W*s*(r+s)=0) :
    x=y ∨ y=z ∨ x=z := by
  by_cases hr : r=0
  · left; rw [hr,zero_mul] at dx; linear_combination -dx
  by_cases hs : s=0
  · right; left; rw [hs,zero_mul] at dy; linear_combination -dy
  by_cases hd : r+s=0
  · right; right; linear_combination -dx-dy-h*hd
  exfalso
  apply old
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right hs)).resolve_right hr,
    (mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_right hd)).resolve_right hr,
    (mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_right hd)).resolve_right hs⟩

private theorem symmetric_zero {K : Type*} [Field K] (x y : K)
    (nc : ∀ u : K, u^3≠2) (eqn : 2*x^3+y^3=0) : x=0 ∧ y=0 := by
  by_cases hx : x=0
  · subst x; simp at eqn; exact ⟨rfl,eqn⟩
  exfalso
  apply nc (-y/x)
  field_simp
  linear_combination -eqn

public theorem noncube_collision {K : Type*} [Field K] (x y z : K)
    (nc : ∀ u : K, u^3≠2) (eqn : x^3+y^3+z^3=0)
    (rep : x=y ∨ y=z ∨ x=z) : x=0 ∧ y=0 ∧ z=0 := by
  rcases rep with h|h|h
  · subst y
    obtain ⟨a,b⟩ := symmetric_zero x z nc (by linear_combination eqn)
    exact ⟨a,a,b⟩
  · subst z
    obtain ⟨a,b⟩ := symmetric_zero y x nc (by linear_combination eqn)
    exact ⟨b,a,a⟩
  · subst z
    obtain ⟨a,b⟩ := symmetric_zero x y nc (by linear_combination eqn)
    exact ⟨a,b,a⟩

/-- The Hasse inequality for an order 3h gives the strict quotient bound
already at p=2. -/
public theorem quotient_below_prime (p h : ℤ) (hp : 2≤p)
    (hasse : (3*h-p-1)^2≤4*p) : h<p := by
  by_contra! hn
  have a : 0≤(3*h-p-1)-(2*p-1) := by omega
  have b : 0≤(3*h-p-1)+(2*p-1) := by omega
  nlinarith only [hasse,mul_nonneg a b,
    mul_nonneg (show 0≤p-2 by omega) (show 0≤p by omega)]

/-- A nonboundary integral reduction killed by m forces a smaller prime in m. -/
public theorem small_factor {G : Type*} [AddGroup G] [Fintype G] (g : G) (p m : ℕ)
    (hg : g≠0) (kill : m • g=0) (size : Fintype.card G<p) :
    ∃ q : ℕ, q.Prime ∧ q∣m ∧ q∣Fintype.card G ∧ q<p := by
  have ho : addOrderOf g≠1 := by simpa using hg
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd ho
  have hc : q∣Fintype.card G := hd.trans addOrderOf_dvd_card
  refine ⟨q,hq,hd.trans (addOrderOf_dvd_of_nsmul_eq_zero kill),hc,?_⟩
  exact lt_of_le_of_lt (Nat.le_of_dvd Fintype.card_pos hc) size

#print axioms quotient_below_prime
#print axioms small_factor
#print axioms collision
#print axioms noncube_collision
#print axioms tangent
#print axioms level
#print axioms exact
#print axioms hard_level
end ThreeCubesResearch.PrescribedDoubleDenominator
