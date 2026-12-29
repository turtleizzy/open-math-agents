import Dec29MapThreeBasis

/-! A cube in a pure cubic field has one of three possible classes in the ground field. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K]

variable [CharZero K]

def Linked (a b : K) : Prop := ∃ u : K, b=u^3 ∨ b=a*u^3 ∨ b=a^2*u^3

theorem linked {a b : K} (ha : ∀ u : K, u^3≠a)
    {r : RootRing a} (hr : r^3=AdjoinRoot.of _ b) : Linked a b := by
  obtain ⟨x,y,z,rfl⟩ := small_repr r
  obtain ⟨h0,h1,h2⟩ := cubic_relation hr
  have h3 : (3:K)≠0 := by norm_num
  replace h1 := (mul_eq_zero.mp h1).resolve_left h3
  replace h2 := (mul_eq_zero.mp h2).resolve_left h3
  by_cases hy : y=0
  · subst y
    simp only [zero_pow (by decide : 2≠0), mul_zero, zero_mul, add_zero] at h2
    rcases mul_eq_zero.mp h2 with hx|hz
    · have hxx : x=0 := eq_zero_of_pow_eq_zero hx
      refine ⟨z,Or.inr (Or.inr ?_)⟩
      subst x
      linear_combination -h0
    · refine ⟨x,Or.inl ?_⟩
      subst z
      linear_combination -h0
  have ht : x^3=a^2*z^3 := by
    apply mul_left_cancel₀ hy
    linear_combination x*h1 - a*z*h2
  have hz : z=0 := by
    by_contra nz
    have nx : x ≠ 0 := by
      have na : a ≠ 0 := by rintro rfl; exact ha 0 (by norm_num)
      intro hx
      exact mul_ne_zero (pow_ne_zero 2 na) (pow_ne_zero 3 nz) (by rw [← ht,hx]; ring)
    apply ha (a*z/x)
    rw [div_pow,div_eq_iff (pow_ne_zero _ nx),ht]
    ring
  subst z
  have hx : x=0 := eq_zero_of_pow_eq_zero (n:=3) (by simpa using ht)
  subst x
  refine ⟨y,Or.inr (Or.inl ?_)⟩
  linear_combination -h0

theorem conic_transfer {a b : K} (ha : ∀ u : K, u^3≠a)
    {A B p q Q W Z : Polynomial (RootRing a)} {d : ℕ}
    (h0 : p^3+3*p*q^2*Q-C (AdjoinRoot.of _ b) = A*W+Q*B*Z)
    (h1 : 3*p^2*q+q^3*Q=A*Z+B*W)
    (hd : (A^2-Q*B^2).natDegree = 2*d) (h3 : ¬3 ∣ d) :
    Linked a b := by
  let _ : Fact (Irreducible (X^3-C a)) :=
    ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) ha⟩
  by_contra hn
  have hb : ∀ t : RootRing a, t^3 ≠ AdjoinRoot.of _ b :=
    fun _ h => hn (linked ha h)
  exact h3 (conic_degree hb h0 h1 hd)

#print axioms linked
#print axioms conic_transfer

end ThreeCubesResearch.MapThree
