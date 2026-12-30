import Dec30QCNormPrime
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.GCongr

/-! Primitive integer input sums and third coordinates at cube-free levels. -/
namespace ThreeCubesResearch.QC

namespace Center

def Free (n : ℤ) : Prop := ∀ r : ℕ, r.Prime → ¬(r:ℤ)^3 ∣ n

structure Inc (n p q h s y u : ℤ) : Prop where
  level : q^3 = n+p*(2*p^2+3*h)
  third : q^2*u = n-(p^2+h)*s
  pair : 3*q^3*y = p*(3*p^2+4*h)*s-3*p*n+h*(2*p^2+3*h)
  surface : n = s*(s^2-3*s*y+3*y^2)+u^3

def bracket (p q h y u : ℤ) :=
  3*q*(p^2+h)*y+p*(3*p^2+4*h)*u-p*q*h

variable {n p q h s y u : ℤ}

theorem identity (hi : Inc n p q h s y u) :
    h^2*(2*p^2+3*h)=q^2*bracket p q h y u := by
  unfold bracket
  linear_combination p*h*hi.level - (p^2+h)*hi.pair - p*(3*p^2+4*h)*hi.third

theorem common_h (hi : Inc n p q h s y u) {r : ℕ} (hr : r.Prime)
    (hp : (r:ℤ) ∣ p) (hq : (r:ℤ) ∣ q) : (r:ℤ) ∣ h := by
  have hd : (r:ℤ)^2 ∣ 3*h^3 := by
    rw [show 3*h^3=q^2*bracket p q h y u-p^2*(2*h^2) by
      rw [← identity hi];ring]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hq 2) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp 2) _)
  by_contra hn
  have hc := (Nat.prime_iff_prime_int.mp hr).coprime_iff_not_dvd.mpr hn
  have h₀ : (r:ℤ)^2 ∣ 3 := hc.pow.dvd_of_dvd_mul_right hd
  have h₁ : r^2 ≤ 3 := Nat.le_of_dvd (by decide) (by exact_mod_cast h₀)
  nlinarith [hr.two_le]

theorem common_cube {r a b c : ℤ} (hr : Prime r)
    (hi : Inc n (r*a) (r*b) (r*c) s y u) : r^3 ∣ n := by
  let M := r*b^3-2*r*a^3-3*a*c
  have he : n=r^2*M := by
    unfold M
    linear_combination -hi.level
  by_contra hn
  have hc : IsCoprime r (3*c) := by
    apply hr.coprime_iff_not_dvd.mpr
    rintro ⟨k,hk⟩
    apply hn
    refine ⟨b^3-2*a^3-a*k,?_⟩
    unfold M at he
    linear_combination he-r^2*a*hk
  have hc' : IsCoprime r c := hc.of_mul_right_right
  have hs : r ∣ s := by
    apply hc'.dvd_of_dvd_mul_left
    refine ⟨M-a^2*s-b^2*u,?_⟩
    apply mul_left_cancel₀ hr.ne_zero
    linear_combination hi.third+he
  obtain ⟨w,hw⟩ := hs
  have h₀ : r ∣ 3*c*c := by
    refine ⟨3*b^3*y-a*(3*r*a^2+4*c)*w+3*a*M-2*a^2*c,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne_zero)
    rw [hw] at hi
    have hp := hi.pair
    rw [he] at hp
    linear_combination -hp
  exact hr.not_isUnit ((hc.mul_right hc').isUnit_of_dvd h₀)

theorem coprime (hf : Free n) (hi : Inc n p q h s y u) : IsCoprime p q := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro r hr hp hq
  have hp' : (r:ℤ) ∣ p := Int.natAbs_dvd_natAbs.mp (by simpa using hp)
  have hq' : (r:ℤ) ∣ q := Int.natAbs_dvd_natAbs.mp (by simpa using hq)
  obtain ⟨c,rfl⟩ := common_h hi hr hp' hq'
  obtain ⟨a,rfl⟩ := hp'
  obtain ⟨b,rfl⟩ := hq'
  exact hf r hr (common_cube (Nat.prime_iff_prime_int.mp hr) hi)

#print axioms identity
#print axioms common_cube
#print axioms coprime

end Center

end ThreeCubesResearch.QC
