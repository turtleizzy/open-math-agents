import Dec27GEPositive
import Mathlib.Data.Nat.Prime.Int

/-! Exact d=r mark. A split conic and an obstruction to affine lines. -/

namespace ThreeCubesResearch.Dec27GE.Positive

def F (r s t v : ℤ) := L r s t v r

theorem split_row (m t S V : ℤ)
    (h : F 1 S (3*t^2) V=12*m) :
    (4*t*V)^2-(8*t^2*S-(3*t^4+4*t^2+1))^2 =
      64*m*t^2-9*t^8-72*t^6+42*t^4-8*t^2-1 := by
  unfold F L at h
  have he : -4*t^2*(1-S+S^2)+(1+S)*3*t^4+V^2+S = 4*m := by
    have ha : 3*(-4*t^2*(1-S+S^2)+(1+S)*3*t^4+V^2+S)=3*(4*m) := by linear_combination h
    omega
  linear_combination 16*t^2*he

theorem shifted_row (a s r : ℤ) :
    F r (2*r+s) (3*r+2*s+2*a) (r+2*s-2*a) =
      4*(3*a*(2*a-s)*r+s*(a^2-s^2)) := by
  unfold F L
  ring

theorem product (r s t v : ℤ) :
    F r s t v = t*(s+r)*(t-s-r) +
      3*(-r^2*t+r^2*s+2*r*t*s+r*v^2-t*s^2) := by
  unfold F L
  ring

theorem factor_units (r s t v : ℤ) (h : F r s t v % 9=1 ∨ F r s t v % 9=8) :
    ¬3 ∣ t ∧ ¬3 ∣ s+r ∧ ¬3 ∣ t-s-r := by
  rw [product] at h
  have hu : ¬3 ∣ t*(s+r)*(t-s-r) := by omega
  refine ⟨fun hd => hu ?_, fun hd => hu ?_, fun hd => hu ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_right hd _

theorem cube_residue (t : ℤ) :
    (-5*t^3)%9=0 ∨ (-5*t^3)%9=4 ∨ (-5*t^3)%9=5 := by
  obtain ⟨q,h⟩ : ∃ q : ℤ, t=3*q ∨ t=3*q+1 ∨ t=3*q-1 := by
    by_cases h : t%3=2
    · exact ⟨t/3+1, by omega⟩
    · exact ⟨t/3, by omega⟩
  rcases h with rfl|rfl|rfl <;> ring_nf <;> omega

theorem first_unit (r s t v : ℤ) (h : F r s t v % 9=1 ∨ F r s t v % 9=8) :
    ¬3 ∣ r := by
  obtain ⟨ht,hs,he⟩ := factor_units r s t v h
  rintro ⟨q,rfl⟩
  have hts : t%3=1 ∨ t%3=2 := by omega
  have hss : s%3=1 ∨ s%3=2 := by omega
  obtain ⟨w,hw⟩ : 3 ∣ s+t := by rcases hts with hts|hts <;> rcases hss with hss|hss <;> omega
  have hsw : s=3*w-t := by omega
  subst s
  have hc := cube_residue t
  unfold F L at h
  ring_nf at h hc
  omega

theorem slope (x y : ℤ) (h : ∀ k : ℤ, ¬3 ∣ x+k*y) : 3 ∣ y := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  have hx : x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy|hy <;> omega

theorem second_difference (r s t v a b c d : ℤ) :
    F (r+3*a) (s+3*b) (t+3*c) (v+d) +
    F (r-3*a) (s-3*b) (t-3*c) (v-d) - 2*F r s t v =
    6*r*d^2+9*(-8*a^2*t+6*a^2*s+12*a*b*r+8*a*b*t-16*a*c*r+4*a*c*t+
         8*a*c*s+4*a*d*v-8*b^2*t+8*b*c*r+4*b*c*t-16*b*c*s+2*c^2*r+2*c^2*s) := by
  unfold F L
  ring

theorem line_direction (n r s t v a b c d : ℤ)
    (hn : n%9=2 ∨ n%9=7)
    (h : ∀ k : ℤ, F (r+k*a) (s+k*b) (t+k*c) (v+k*d)=4*n) :
    3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d := by
  have hh (k : ℤ) : F (r+k*a) (s+k*b) (t+k*c) (v+k*d) % 9=1 ∨
      F (r+k*a) (s+k*b) (t+k*c) (v+k*d) % 9=8 := by rw [h]; omega
  have ha := slope r a fun k => first_unit _ _ _ _ (hh k)
  have hc := slope t c fun k => (factor_units _ _ _ _ (hh k)).1
  have hb : 3 ∣ b := by
    have hu : 3 ∣ b+a := by
      apply slope (s+r)
      intro k
      rw [show s+r+k*(b+a) = s+k*b+(r+k*a) by ring]
      exact (factor_units _ _ _ _ (hh k)).2.1
    omega
  refine ⟨ha,hb,hc,?_⟩
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨C,rfl⟩ := hc
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  simp only [zero_mul, add_zero] at h₀
  simp only [one_mul] at h₁
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at h₂
  have hr : ¬3 ∣ r := first_unit r s t v (by rw [h₀]; omega)
  have he := second_difference r s t v A B C d
  rw [h₁,h₂,h₀,mul_assoc (6 : ℤ) r (d^2)] at he
  have hd : 3 ∣ r*d^2 := by omega
  have hp : Nat.Prime 3 := by decide
  have hpz : Prime (3:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp hp
  exact hpz.dvd_of_dvd_pow ((hpz.dvd_or_dvd hd).resolve_left hr)

end ThreeCubesResearch.Dec27GE.Positive

#print axioms ThreeCubesResearch.Dec27GE.Positive.split_row
#print axioms ThreeCubesResearch.Dec27GE.Positive.shifted_row
#print axioms ThreeCubesResearch.Dec27GE.Positive.first_unit
#print axioms ThreeCubesResearch.Dec27GE.Positive.line_direction
