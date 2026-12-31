import Mathlib

/-! When a is a unit and x has the same first digit, cubing loses at most one digit. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


theorem nat_prime (hp : Nat.Prime p) : Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa)

theorem unit_prod (hp : Nat.Prime p) (u : ¬(p:ℤ) ∣ a)
    (e : (p:ℤ) ∣ x-a) (v : (p:ℤ)^w ∣ x^3-a^3) :
    (p:ℤ)^w ∣ (p:ℤ)*(x-a) := by
  have h := nat_prime hp
  have g := fun z : (p:ℤ) ∣ a^2 => u (h.dvd_of_dvd_pow z)
  obtain ⟨b,r⟩ := e
  have t : x=a+p*b := by linarith only [r]
  by_cases f : p=3
  · subst p
    norm_num only [Nat.cast_ofNat] at g t v ⊢
    let C := a^2+3*(a*b+b^2)
    have l : ¬(3:ℤ) ∣ C := by
      intro z
      apply g
      obtain ⟨d,e⟩ := z
      unfold C at e
      exact ⟨d-(a*b+b^2),by linarith only [e]⟩
    rw [show x^3-a^3=C*(3*(x-a)) by unfold C;rw [t];ring] at v
    exact (nat_prime Nat.prime_three).pow_dvd_of_dvd_mul_left _ l v
  have z : ¬ (p:ℤ) ∣ 3 := fun k =>
    f ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast k))
  have l : ¬ (p:ℤ) ∣ x^2+x*a+a^2 := by
    intro k
    have q := dvd_sub k (dvd_mul_right (p:ℤ) (3*a*b+p*b^2))
    rw [show x^2+x*a+a^2-p*(3*a*b+p*b^2)=3*a^2 by rw [t];ring] at q
    exact g ((h.dvd_or_dvd q).resolve_left z)
  rw [show x^3-a^3=(x^2+x*a+a^2)*(x-a) by ring] at v
  exact dvd_mul_of_dvd_right (h.pow_dvd_of_dvd_mul_left _ l v) _

#print axioms unit_prod

end
end ThreeCubesResearch.Shared
