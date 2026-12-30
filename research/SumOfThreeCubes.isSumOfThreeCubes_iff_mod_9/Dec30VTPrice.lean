import Dec30VTRecover
import Dec30WTOverlap

/-! The exact shared gcd and an absolute size test for the class support of a quartic row. -/
namespace ThreeCubesResearch.VT.Chart

open NX.Toric WT

set_option maxHeartbeats 1700000

variable {n U V : ℤ} {p : Chart n}

def core (p : Chart n) (U V : ℤ) := p.b*p.P U V*V

theorem cost (p : Chart n) (U V : ℤ) :
    p.k.natAbs^3*(p.core U V).natAbs^2=p.b.natAbs*(p.C U V).natAbs := by
  have i : p.k^3*(p.core U V)^2=p.b*p.C U V := by unfold core C;ring
  simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs i

namespace Ready

variable (h : p.Ready U V)

include h

theorem private_units : IsCoprime (U*p.W U V) (p.k^3*p.P U V*V) := by
  obtain ⟨_,a,b,v⟩ := h.factors
  have u : IsCoprime U (p.P U V) := by
    rw [show p.P U V= -(p.a*p.b*V)+n*U by unfold P;ring]
    exact ((a.mul_right b).mul_right v).neg_right.add_mul_right_right _
  exact ((h.Uprivate.1.pow_right.mul_right u).mul_right v).mul_left
    ((h.Wprivate.1.pow_right.mul_right h.Pprivate.2.2.symm).mul_right h.Wprivate.2.2)

theorem price : overlap (p.A U V) (p.B U V) (p.C U V)=
    (p.core U V).natAbs * Nat.gcd p.b.natAbs (p.k^3*p.P U V*V).natAbs := by
  have cp := Int.isCoprime_iff_nat_coprime.mp h.coprime
  have e : Nat.gcd (p.B U V*p.C U V).natAbs (p.C U V*p.A U V).natAbs =
      (p.C U V).natAbs := by
    rw [mul_comm (p.B U V),Int.natAbs_mul,Int.natAbs_mul,Nat.gcd_mul_left,
      cp.symm.gcd_eq_one,mul_one]
  have i : p.A U V*p.B U V=p.core U V*((U*p.W U V)^3*p.b) := by
    unfold A B core;ring
  have j : p.C U V=p.core U V*(p.k^3*p.P U V*V) := by unfold C core;ring
  have t := Int.isCoprime_iff_nat_coprime.mp (h.private_units.pow_left (m:=3))
  unfold overlap
  rw [e,i,j,Int.natAbs_mul (p.core U V) _,Int.natAbs_mul (p.core U V) _,
    Int.natAbs_mul ((U*p.W U V)^3) _,Nat.gcd_mul_left,
    t.gcd_mul_left_cancel]

theorem gcd_bound :
    overlap (p.A U V) (p.B U V) (p.C U V) ∣ (p.b*p.core U V).natAbs := by
  rw [h.price,Int.natAbs_mul p.b _,mul_comm p.b.natAbs]
  exact mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)

theorem atoms : volume (p.A U V*(p.B U V)^2) ∣ (p.core U V).natAbs := by
  have row := p.row U V
  obtain ⟨a,b,_⟩ := row.nz h.nonzero
  have i : p.A U V*(p.B U V)^2=p.core U V*V*(p.b*U*p.W U V^2)^3 := by
    unfold A B core;ring
  have z := mul_ne_zero a (pow_ne_zero 2 b)
  rw [i] at z
  have nz := left_ne_zero_of_mul (left_ne_zero_of_mul z)
  refine (Finset.prod_dvd_prod_of_subset _ _ (fun t => t) ?_).trans
    (Nat.prod_primeFactors_dvd (p.core U V).natAbs)
  intro q v
  have t := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp v).1
  apply Nat.mem_primeFactors.mpr
  refine ⟨t,?_,Int.natAbs_ne_zero.mpr nz⟩
  have ne : ¬ 3 ∣ ordAt q (p.A U V*(p.B U V)^2) := (Finset.mem_filter.mp v).2
  rw [i,ord_mul q (left_ne_zero_of_mul z) (right_ne_zero_of_mul z),ord_pow] at ne
  have d : q ∣ (p.core U V*V).natAbs :=
    Nat.dvd_of_factorization_pos (show ordAt q (p.core U V*V)≠0 by omega)
  rw [Int.natAbs_mul] at d
  rcases t.dvd_mul.mp d with a|a
  · exact a
  rw [core,Int.natAbs_mul]
  exact dvd_mul_of_dvd_right a _

theorem bound :
    p.k.natAbs^3 * (volume (p.A U V*(p.B U V)^2))^2 ≤
      p.b.natAbs*(p.C U V).natAbs := by
  have z : p.core U V≠0 := by
    intro e
    exact h.nonzero (by rw [D,show p.k*p.b*p.P U V*V=p.k*p.core U V by unfold core;ring,e];ring)
  rw [←cost]
  have i := Nat.le_of_dvd (Int.natAbs_pos.mpr z) h.atoms
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left i _)

#print axioms price
#print axioms gcd_bound
#print axioms bound

end Ready

end ThreeCubesResearch.VT.Chart
