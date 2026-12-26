import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree

/-! Arithmetic certificates for the rough multiplier construction.
The counting and height inequalities are external paper arguments. -/

namespace ThreeCubesResearch.Global63

/-- The two-variable character sum separates into a difference kernel and two weights. -/
theorem slope_product {L x y a b : ℤ}
    (ha : 6*a = 3*L*(x-y) + x*y + 3*L^2)
    (hb : 6*b = 3*L*(x-y) - x*y - 3*L^2) :
    12*(a^3+b^3) = L*(x-y)*(x^2+3*L^2)*(y^2+3*L^2) := by
  apply mul_left_cancel₀ (show (18:ℤ) ≠ 0 by decide)
  rw [show 18*(12*(a^3+b^3))=(6*a)^3+(6*b)^3 by ring,ha,hb]
  ring

theorem slope_ratio {F : Type} [Field F] {X t : F}
    (h : X+t ≠ 0) (hd : X^2+3 ≠ 0) :
    ∃ Y : F, X-Y ≠ 0 ∧ X*Y+3=t*(X-Y) := by
  refine ⟨(t*X-3)/(X+t),?_,?_⟩
  · intro e
    apply hd
    have eq := (eq_div_iff h).mp (sub_eq_zero.mp e)
    linear_combination eq
  · field_simp
    ring

/-- The fixed genus-one equation for the pair of rational ratios,
after clearing its denominator. -/
theorem modular_numerator (a b u v : ℤ) :
    ((a+b)*u)^3 + 3*((a-b)*u)^2*((a+b)*u) + 4*v^3 =
      4*((a^3+b^3)*u^3+v^3) := by ring

def quotientCubic (N c r u w : ℤ) :=
  c*u^3 + 3*r^2*u^2*w + 3*r*N*u*w^2 + N^2*w^3

theorem quotient_value {N c r a b : ℤ} (h : a^3+b^3+r^3=N*c) (u w : ℤ) :
    (a*u)^3+(b*u)^3+(r*u+N*w)^3=N*quotientCubic N c r u w := by
  unfold quotientCubic
  linear_combination u^3*h

theorem quotient_increment (N c r u w d : ℤ) :
    quotientCubic N c r u (w+d) - quotientCubic N c r u w =
    3*d*(r*u+N*w)^2 + 3*N*d^2*(r*u+N*w) + N^2*d^3 := by
  unfold quotientCubic
  ring

/-- Joint primitivity survives the index-N substitution even at primes of N. -/
theorem primitive_quotient {N c r u w a b d : ℤ}
    (hab : IsCoprime a b) (huw : IsCoprime u w)
    (ht : IsCoprime N (quotientCubic N c r u w))
    (hx : d ∣ a*u) (hy : d ∣ b*u) (hz : d ∣ r*u+N*w) : IsUnit d := by
  obtain ⟨s,t,h⟩ := hab
  have hu : d ∣ u := by
    have he : s*(a*u)+t*(b*u)=u := by linear_combination u*h
    exact he ▸ dvd_add (dvd_mul_of_dvd_right hx s) (dvd_mul_of_dvd_right hy t)
  have hNw : d ∣ N*w := by
    simpa using dvd_sub hz (dvd_mul_of_dvd_right hu r)
  have hN := (huw.of_isCoprime_of_dvd_left hu).dvd_of_dvd_mul_right hNw
  apply ht.isUnit_of_dvd' hN
  have he : quotientCubic N c r u w =
      u*(c*u^2+3*r^2*u*w+3*r*N*w^2)+N*(N*w^3) := by
    unfold quotientCubic
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hN _)

/-- A rough integer whose ratio to its radical is small is squarefree. -/
theorem squarefree_from_defect {n z : ℕ} (hn : n ≠ 0)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n → z < p)
    (hsmall : n / (∏ p ∈ n.primeFactors, p) ≤ z) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro p hp ⟨m,he⟩
  have hm : m ≠ 0 := by intro e; simp [e] at he; contradiction
  have hpn : p ∣ n := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hf : (p*m).primeFactors = n.primeFactors := by
    have h' : n = p^2*m := by simpa [sq] using he
    rw [h',Nat.primeFactors_mul hp.ne_zero hm,
      Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm,Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
  have h := Nat.prod_primeFactors_dvd (p*m)
  rw [hf] at h
  have hd : p ∣ n / (∏ q ∈ n.primeFactors, q) := by
    rw [Nat.dvd_div_iff_mul_dvd (Nat.prod_primeFactors_dvd n)]
    exact (mul_dvd_mul_right h _).trans (dvd_of_eq (by rw [mul_comm,← mul_assoc,← he]))
  have hpos : 0 < n / (∏ q ∈ n.primeFactors, q) := by
    apply Nat.pos_of_ne_zero
    intro e
    have hmul := Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)
    rw [e,mul_zero] at hmul
    exact hn hmul.symm
  exact (hrough p hp hpn).not_ge ((Nat.le_of_dvd hpos hd).trans hsmall)

end ThreeCubesResearch.Global63
