import Dec26ThuePrimePairSum
import Mathlib.Tactic

/-! Arithmetic on the unit pair-sum plane and finite bounds for
the localization averages. The rank and average theorems are on paper. -/
namespace ThreeCubesResearch.AGI.UnitPlane
open ThreeCubesResearch.Dec26ThuePrimePairSum

set_option maxHeartbeats 1600000

theorem model (m x y z : ℚ) (hs : x + y = 1) :
    x^3 + y^3 + z^3 = m ↔
      (-12*z)^3 - 432*(1-4*m) = (36*(x-y))^2 := by
  obtain rfl := show y = 1 - x by linarith only [hs]
  constructor
  · intro h
    linear_combination -1728 * h
  · intro h
    linear_combination (-1 / 1728 : ℚ) * h

theorem coordinates (m u v : ℚ) (h : v^2 + v = u^3 + 27*m - 7) :
    ((5+v)/9)^3 + ((4-v)/9)^3 + (-u/3)^3 = m ∧
    (5+v)/9 + (4-v)/9 = 1 ∧
    (4*u)^3 - 432*(1-4*m) = (4*(2*v+1))^2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 27 : ℚ) * h
  · ring
  · linear_combination -64 * h

theorem lift (m a b q : ℤ)
    (he : b^2 + b*q^3 = a^3 + (27*m-7)*q^6)
    (ha : 3 ∣ a) (hb : IsCoprime b q) :
    ∃ x y z : ℤ, 9*x = 5*q^3 + b ∧ 9*y = 4*q^3 - b ∧ 3*z = -a ∧
      x + y = q^3 ∧ x^3 + y^3 + (z*q)^3 = m*(q^3)^3 ∧
      ∀ d : ℤ, q^3 ∣ d*x → q^3 ∣ d := by
  have he' : (2*b+q^3)^2 = 4*a^3 + 3^3*((4*m-1)*q^6) := by
    linear_combination 4 * he
  have h9 : (9:ℤ) ∣ 2*b+q^3 :=
    cusp_lift Int.prime_three ha he'
  have hx : 9 ∣ 5*q^3 + b := by omega
  have hy : 9 ∣ 4*q^3 - b := by omega
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := show 3 ∣ -a by omega
  refine ⟨x,y,z,hx.symm,hy.symm,hz.symm,?_,?_,?_⟩
  · omega
  · have horig := reciprocal (27*m) 1 a b q (by simpa using he)
    rw [hx,hy,show -3*a*q = 9*(z*q) by linear_combination 3*q*hz] at horig
    linarith only [show 729*(x^3+y^3+(z*q)^3 - m*(q^3)^3)=0 by
      linear_combination horig]
  · have hcop : IsCoprime (9*x) (q^3) := by
      rw [← hx, add_comm, mul_comm 5]
      exact hb.pow_right.add_mul_left_left 5
    exact fun _ hd => hcop.of_mul_left_right.symm.dvd_of_dvd_mul_right hd

theorem unit_criterion {q x : ℤ} (hq : 0 < q)
    (hc : ∀ d : ℤ, q^3 ∣ d*x → q^3 ∣ d) : q^3 ∣ x ↔ q = 1 := by
  constructor
  · intro h
    have hd := hc 1 (by simpa using h)
    have hle := Int.le_of_dvd (show (0:ℤ) < 1 by decide) hd
    by_contra he
    have h2 : 2 ≤ q := by omega
    have h3 : (2:ℤ)^3 ≤ q^3 := by gcongr
    omega
  · rintro rfl
    simp

theorem isogeny (H U V : ℚ) (h : V^2 = U^3 + 16*H) (hu : U ≠ 0) :
    (V*(U^3-128*H)/U^3)^2 = ((U^3+64*H)/U^2)^3 - 432*H := by
  field_simp
  linear_combination (U^3-128*H)^2 * h

def typeThree (H : ZMod 9) : Prop := H = 1 ∨ H = 2 ∨ H = 6

instance (H : ZMod 9) : Decidable (typeThree H) := by
  unfold typeThree
  infer_instance

theorem unit_step :
    ∀ H U V : ZMod 9, typeThree H → V^2 = U^3 + 16*H →
      3*U ≠ 0 → 3*(U^3 + 64*H) ≠ 0 := by
  decide +kernel

theorem component :
    ∀ H w d : ZMod 9, 3*d^2 = 4*w^3-H →
      (typeThree H → 3*d ≠ 0) ∧ (H = 4 → 3*d = 0 ∧ 3*w = 3) := by
  decide +kernel

theorem chord (w₁ w₂ d₁ d₂ H : ℤ)
    (h₁ : 3*d₁^2 = 4*w₁^3-H) (h₂ : 3*d₂^2 = 4*w₂^3-H) :
    (36*d₁-36*d₂)*(36*d₁+36*d₂) =
      (12*w₁-12*w₂)*((12*w₁)^2+12*w₁*(12*w₂)+(12*w₂)^2) := by
  linear_combination 432*h₁ - 432*h₂

theorem chord_unit :
    ∀ w u : ZMod 9, 3*w = 3 → 3*u = 3 → w^2 + w*u + u^2 = 3 := by
  decide +kernel

theorem dyadic :
    ∀ b t : ZMod 4, 2*b ≠ 0 → 2*t ≠ 0 →
      ∀ v : ZMod 4, v^2 ≠ 2*t^3 + b^2 := by
  decide +kernel

theorem split (H r : ℚ) (h : r^3 = 2*H) :
    (6*r)^3 = 432*H ∧ (-r^2)^3 = -4*H^2 ∧
      -6*r*H = -3*r^4 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination 216*h
  · linear_combination -(r^3+2*H)*h
  · linear_combination 3*r*h

/-- N is the order of the Selmer group, M counts elements escaping
all selected hyperplanes and Z counts nonzero elements in all of them. -/
theorem large (N M Z : ℕ) (h : 9 ≤ N) (h₁ : 3*M ≤ 2*N)
    (h₂ : 9*M ≤ 4*N ∨ N ≤ 3*(Z+1)) :
    M+3 ≤ N ∧ 3*M+6 ≤ 2*N+3*Z := by
  omega

theorem weighted (N M Z hit : ℕ) (h : N = 3 ∨ 9 ≤ N)
    (h₁ : 3*M ≤ 2*N) (h₂ : 9*M ≤ 4*N ∨ N ≤ 3*(Z+1))
    (h₃ : N = 3 → 0 < M → hit = 1) :
    M+3 ≤ N+2*hit ∧ 3*M+6 ≤ 2*N+3*Z+6*hit := by
  rcases h with h | h
  · by_cases hm : 0 < M
    · have := h₃ h hm
      omega
    · omega
  · obtain ⟨ha,hb⟩ := large N M Z h h₁ h₂
    omega

#print axioms model
#print axioms coordinates
#print axioms lift
#print axioms unit_criterion
#print axioms isogeny
#print axioms unit_step
#print axioms component
#print axioms chord
#print axioms chord_unit
#print axioms dyadic
#print axioms split
#print axioms large
#print axioms weighted
end ThreeCubesResearch.AGI.UnitPlane
