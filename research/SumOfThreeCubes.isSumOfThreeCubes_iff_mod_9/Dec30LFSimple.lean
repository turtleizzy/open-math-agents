import Dec30LFPolynomial

/-! The scalar value of a simple contact is determined modulo the square by its residues modulo the underlying primes. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


open Polynomial
open scoped Polynomial

variable {m : ℕ} {x y : ℤ}

theorem coprime_change (h : IsCoprime (m:ℤ) x)
    (u : ∀ p : ℕ, p.Prime → p ∣ m → (p:ℤ) ∣ y-x) : IsCoprime (m:ℤ) y := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd'
  intro p k d e
  have f : (p:ℤ) ∣ x := by simpa using dvd_sub (Int.natCast_dvd.mpr e) (u p k d)
  obtain ⟨a,b,c⟩ := h
  rw [←Int.natCast_dvd_natCast,Nat.cast_one,←c]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr d) a)
    (dvd_mul_of_dvd_right f b)

theorem simple_lift (P : ℤ[X]) (u : IsCoprime (m:ℤ) ((derivative P).eval x))
    (a : (m:ℤ)^2 ∣ P.eval x) (b : (m:ℤ)^2 ∣ P.eval y)
    (e : ∀ p : ℕ, p.Prime → p ∣ m → (p:ℤ) ∣ y-x) :
    (m:ℤ)^2 ∣ y-x := by
  obtain ⟨k,h⟩ := P.binomExpansion x (y-x)
  rw [add_sub_cancel] at h
  have l : IsCoprime (m:ℤ) ((derivative P).eval x+k*(y-x)) := by
    apply coprime_change u
    intro p hp dp
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (e p hp dp) k
  apply l.pow_left.dvd_of_dvd_mul_left
  rw [show ((derivative P).eval x+k*(y-x))*(y-x)=P.eval y-P.eval x by rw [h];ring]
  exact dvd_sub b a

theorem dual_lift {n a b c : ℤ} (u : IsCoprime (m:ℤ) (3*den n x a b c))
    (r : (m:ℤ)^2 ∣ dual n x a b c) (s : (m:ℤ)^2 ∣ dual n y a b c)
    (e : ∀ p : ℕ, p.Prime → p ∣ m → (p:ℤ) ∣ y-x) :
    (m:ℤ)^2 ∣ y-x :=
  simple_lift (eqn n a b c) (by rw [eqn_deriv];exact u)
    (by rw [eqn_eval];exact r) (by rw [eqn_eval];exact s) e

#print axioms simple_lift
#print axioms dual_lift

end
end ThreeCubesResearch.LF
