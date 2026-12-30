import Mathlib

/-! Multiplicity transport and a real contact bound at a delayed drop. -/
namespace ThreeCubesResearch.IX.Contact

/-- Positive degrees at a drop differ by three times the loss of
multiplicity. Each transferred multiplicity is positive. -/
theorem carry {d m b g f e k i j : ℤ}
    (h₁ : d+m = 3*f) (h₂ : b+m = 3*e) (h₃ : k+i=f)
    (h₄ : i+j=e) (h₅ : b<d) (h₆ : j ≥ 0) (h₇ : k ≤ g) (h₈ : i ≥ 0) :
    0 < f-e ∧ f-e ≤ k ∧ k = j+(f-e) ∧ 3*k-d=3*j-b ∧
    0 < g+f-2*k+1 := by omega

/-- Three common clusters carry three real contacts. Here a,b,c
are the exponents g+f−2k+1 for the corresponding multiplicities. -/
theorem sum {a b c A B C P : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hP : 0 ≤ P)
    (h₁ : P ≤ a*A) (h₂ : P ≤ b*B) (h₃ : P ≤ c*C) :
    9*P ≤ (a+b+c)*(A+B+C) := by
  have pair {x y U V : ℝ} (hx : 0 < x) (hy : 0 < y)
      (hU : P ≤ x*U) (hV : P ≤ y*V) : 2*P ≤ x*V+y*U := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    linarith [mul_le_mul_of_nonneg_left hU (sq_nonneg y),
      mul_le_mul_of_nonneg_left hV (sq_nonneg x),
      mul_nonneg hP (sq_nonneg (x-y))]
  linarith [pair ha hb h₁ h₂, pair ha hc h₁ h₃, pair hb hc h₂ h₃]

/-- A version using only the individual root bound and no jets. -/
theorem individual {A B C P m : ℝ}
    (h₁ : P ≤ m*A) (h₂ : P ≤ m*B) (h₃ : P ≤ m*C) :
    3*P ≤ m*(A+B+C) := by linarith

/-- A triangular margin with the stated slopes bounds the price
when the denominator is active throughout. -/
theorem triangular {T S α β γ E P : ℝ} (ha : 0 < α) (hb : 0 < β)
    (h₁ : T+S=E) (h₂ : γ=α*T) (h₃ : γ=β*S) (h₄ : 2*γ ≤ 3*P) :
    2*(α*β/(α+β))*E ≤ 3*P := by
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ (add_pos ha hb)).mpr
  linarith [mul_le_mul_of_nonneg_right h₄ (add_pos ha hb).le,
    congrArg (fun x : ℝ => α*β*x) h₁,
    congrArg (fun x : ℝ => β*x) h₂, congrArg (fun x : ℝ => α*x) h₃]

/-- The loss from three matched roots and the p-orders leave only
the following room in the resultant. -/
theorem bound {A B C x y L g f E P μ : ℝ}
    (hE : 0 < E) (hL : 0 < L)
    (h₁ : 9*P ≤ L*(A+B+C))
    (h₂ : A+B+C+2*x+2*y+E ≤ 9*E/2)
    (h₃ : 2*μ*E ≤ 3*P)
    (hg : x=g*E) (hf : y=f*E) :
    6*μ ≤ L*(7/2-2*g-2*f) := by
  apply le_of_mul_le_mul_right _ hE
  rw [hg,hf] at h₂
  linarith [mul_le_mul_of_nonneg_left h₂ hL.le]

#print axioms carry
#print axioms sum
#print axioms individual
#print axioms triangular
#print axioms bound

end ThreeCubesResearch.IX.Contact
