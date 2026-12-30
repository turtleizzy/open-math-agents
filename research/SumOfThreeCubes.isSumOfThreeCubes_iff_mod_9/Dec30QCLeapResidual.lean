import Dec30QCLeapEarly

/-! A plane annihilating a short observation gives exact gradient divisibility at a large supported divisor. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem residual (u : Obs T S q i v) (x : dot V v=0) :
    ∃ d : ℕ, Supported S d ∧ d ∣ q ∧ (q:ℤ) ≤ d*sz v ∧ (d:ℤ) ∣ polar V (T q) := by
  obtain ⟨j,nz⟩ := exists_coord u.nz
  have k := ((track u.line).swap V).dvd j
  rw [pow_one,swap_dot v,x,zero_smul,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    swap_dot (Grad _),mul_comm,zero_sub,dvd_neg] at k
  obtain ⟨d,w,y,t⟩ := Band.cancel u.pos nz
  exact ⟨d,u.support.down w,w,y.trans
    (mul_le_mul_of_nonneg_left (coord _ _) (by positivity)),t _ k⟩

def mass (S : Finset ℕ) := ∏ p ∈ S, p

theorem in_mass (e : p ∈ S) : p ∣ mass S := Finset.dvd_prod_of_mem id e

theorem occurs (u : Supported S d) (f : Active T S) (e : mass S^j < d) :
    ∃ p ∈ S, p^j ∣ d := by
  by_contra! h
  apply e.not_ge
  have y : 0 < mass S := Finset.prod_pos fun p l => (f p l).1.pos
  apply Nat.le_of_dvd (pow_pos y _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp t
  by_cases z : k=0
  · simp [z]
  have m := u.cover p hp ((dvd_pow_self _ z).trans t)
  have k0 : k ≤ j := by
    by_contra! l
    exact h p m ((pow_dvd_pow _ l.le).trans t)
  exact (pow_dvd_pow _ k0).trans (pow_dvd_pow_of_dvd (in_mass m) _)

#print axioms residual
#print axioms occurs
end
end Leap

end ThreeCubesResearch.QC
