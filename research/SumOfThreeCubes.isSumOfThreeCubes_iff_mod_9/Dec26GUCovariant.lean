import BinaryCubicValues
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.GCD

/-! Binary cubic forms of either splitting type. A single congruence
on a cubic covariant guarantees an integral point. For squarefree
3s a divisibility test on the Hessian suffices. -/

namespace ThreeCubesResearch.GUCovariant

open BinaryCubicValues

def H (a b c d u v : ℤ) :=
  (b^2-3*a*c)*u^2+(b*c-9*a*d)*u*v+(c^2-3*b*d)*v^2

def G (a b c d u v : ℤ) :=
  (3*a*u^2+2*b*u*v+c*v^2)*((b*c-9*a*d)*u+2*(c^2-3*b*d)*v) -
  (b*u^2+2*c*u*v+3*d*v^2)*(2*(b^2-3*a*c)*u+(b*c-9*a*d)*v)

set_option maxHeartbeats 800000 in
theorem covariants (a b c d u v : ℤ) :
    4*(H a b c d u v)^3 - (G a b c d u v)^2 =
      27*discriminant a b c d*form a b c d u v^2 := by
  unfold H G discriminant form
  ring

theorem quarter_cube {q : ℚ} {a : ℤ} (eq : 4*q^3=a) :
    ∃ b : ℤ, q=b := by
  have h : q^3=Rat.divInt a 4 := by
    rw [Rat.divInt_eq_div]
    norm_num
    linarith
  have d := Rat.den_dvd a 4
  rw [← h,Rat.den_pow] at d
  have dv : q.den^3 ∣ 4 := by exact_mod_cast d
  have le := Nat.le_of_dvd (by decide : 0<4) dv
  have one : q.den=1 := by
    have pos := q.den_pos
    by_contra ne
    have big := Nat.pow_le_pow_left (show 2≤q.den by omega) 3
    omega
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp one).symm⟩

theorem squarefree_root {q : ℚ} {a b : ℤ} (sq : Squarefree b)
    (eq : b*q^2=(a:ℚ)) : ∃ r : ℤ, q=r := by
  have nb : (b:ℚ)≠0 := by exact_mod_cast sq.ne_zero
  have h : q^2=Rat.divInt a b := by
    rw [Rat.divInt_eq_div,eq_div_iff nb,mul_comm]
    exact eq
  have d := Rat.den_dvd a b
  rw [← h,Rat.den_pow] at d
  have dv : q.den*q.den ∣ b.natAbs := by
    have dd : (q.den:ℤ)^2∣b := by exact_mod_cast d
    simpa only [pow_two,Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dd
  have one : q.den=1 :=
    Nat.isUnit_iff.mp ((Int.squarefree_natAbs.mpr sq) _ dv)
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp one).symm⟩

def Cubic (n s A B C D u v m : ℤ) : Prop :=
  m ≠ 0 ∧ discriminant A B C D * form A B C D u v ^ 2 =
      m^6*s^3*(s^3+4*n)

theorem build {s r z n : ℤ} (eq : 4*z^3-3*s*r^2=s^3+4*n) (par : 2 ∣ s+r) :
    ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n := by
  obtain ⟨a,ha⟩ := par
  refine ⟨a-s,-a,z,by ring,?_⟩
  have hr : r=2*a-s := by omega
  rw [hr] at eq
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination eq

theorem integral {n s A B C D u v m r : ℤ} (ns : s≠0)
    (pt : Cubic n s A B C D u v m)
    (eq : G A B C D u v=9*m^3*s^2*r) (par : 2 ∣ s+r) :
    ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n := by
  obtain ⟨nm,disc⟩ := pt
  have id := covariants A B C D u v
  rw [eq,mul_assoc 27,disc] at id
  let q := 3*m^2*s
  have nq : q≠0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 nm)) ns
  have big : 4*(H A B C D u v)^3 = q^3*(s^3+4*n+3*s*r^2) := by
    dsimp [q]
    linear_combination id
  have nq' : (q:ℚ)≠0 := by exact_mod_cast nq
  have small : 4*((H A B C D u v:ℚ)/q)^3=((s^3+4*n+3*s*r^2:ℤ):ℚ) := by
    rw [div_pow,←mul_div_assoc,div_eq_iff (pow_ne_zero 3 nq'),mul_comm _ ((q:ℚ)^3)]
    exact_mod_cast big
  obtain ⟨z,hz⟩ := quarter_cube small
  rw [hz] at small
  have ez : 4*z^3=s^3+4*n+3*s*r^2 := by exact_mod_cast small
  exact build (z:=z) (by omega) par

/-- The congruence includes parity, without assumptions at two or three. -/
theorem pair_iff {n s : ℤ} (ns : s≠0) :
    (∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n) ↔
    ∃ A B C D u v m : ℤ, Cubic n s A B C D u v m ∧
      18*m^3*s^2 ∣ G A B C D u v+9*m^3*s^3 := by
  constructor
  · rintro ⟨x,y,z,hxy,rfl⟩
    have hs : s= -(x+y) := by omega
    refine ⟨3*s,0,-3*z,x-y,1,0,3,⟨by decide,?_⟩,⟨-x,?_⟩⟩
    · rw [hs]
      unfold discriminant form
      ring
    · rw [hs]
      unfold G
      ring
  · rintro ⟨A,B,C,D,u,v,m,pt,⟨k,hk⟩⟩
    exact integral (r:=2*k-s) ns pt (by linear_combination hk) ⟨k,by ring⟩

#print axioms covariants
#print axioms pair_iff
#print axioms squarefree_root

end ThreeCubesResearch.GUCovariant
