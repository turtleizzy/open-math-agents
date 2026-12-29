import Dec29MapThreePencil
import Dec29AGITransfer

/-! One ramified prime suffices to recover the rational cube class of the target at all primes. -/
namespace ThreeCubesResearch.MapThree

open Polynomial
open ThreeCubesResearch.AGI
variable {p : ℕ} [Fact p.Prime] {a b : ℚ} {d : ℕ}

omit [Fact p.Prime] in
theorem ramified (v : ¬3 ∣ padicValRat p b)
    (u : 3 ∣ padicValRat p b-(d:ℤ)*padicValRat p a) :
    (¬3 ∣ padicValRat p a) ∧ (¬3 ∣ d) := by
  have h : ¬3 ∣ (d:ℤ)*padicValRat p a := by
    intro e
    apply v
    simpa using dvd_add u e
  refine ⟨fun ha => h (dvd_mul_of_dvd_right ha _),?_⟩
  intro hd
  have he : (3:ℤ) ∣ d := by exact_mod_cast hd
  exact h (dvd_mul_of_dvd_left he _)

theorem congruent {r : ℕ} (v : ¬3 ∣ padicValRat p a)
    (h : 3 ∣ padicValRat p b-(d:ℤ)*padicValRat p a)
    {x : ℚ} (ha : a≠0) (hb : b≠0) (he : b=a^r*x^3) : d%3=r%3 := by
  have hx : x≠0 := by rintro rfl; simp [he] at hb
  rw [he,padicValRat.mul (pow_ne_zero r ha) (pow_ne_zero 3 hx),padicValRat.pow,
    padicValRat.pow] at h
  have hh : (3:ℤ) ∣ ((r:ℤ)-d)*padicValRat p a := by
    obtain ⟨y,hy⟩ := h
    refine ⟨y-padicValRat p x,?_⟩
    push_cast at hy
    linear_combination hy
  have p3 := Nat.prime_iff_prime_int.mp Nat.prime_three
  have m := (p3.dvd_or_dvd hh).resolve_right v
  omega

theorem pencil_cube
    (ha : a≠0) (hb : b≠0) (v : ¬3 ∣ padicValRat p b)
    {L : ℚ} (hL : L≠0) (hl : padicValRat p (L^3*a^(d+1)/b)=0)
    (rows : ∀ [Fact (Irreducible (X^3-C a))], Pencil (AdjoinRoot.of (X^3-C a) b) d) :
    ∃ y : ℚ, b=a^(d+1)*y^3 := by
  have h := leading_unit ha hb hL hl
  rw [padicValRat.div hb (pow_ne_zero _ ha),padicValRat.pow] at h
  obtain ⟨va,dd⟩ := ramified v h
  have nc : ∀ x : ℚ, x^3≠a := by
    intro x hx
    apply va
    rw [← hx,padicValRat.pow]
    exact ⟨_,rfl⟩
  let _ : Fact (Irreducible (X^3-C a)) :=
    ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) nc⟩
  obtain ⟨x,hx⟩ := Pencil.linked rows dd
  have hr : ∃ r : ℕ, r<3 ∧ b=a^r*x^3 := by
    rcases hx with h0|h1|h2
    · exact ⟨0,by decide,by simpa using h0⟩
    · exact ⟨1,by decide,by simpa using h1⟩
    · exact ⟨2,by decide,h2⟩
  obtain ⟨r,hlt,e⟩ := hr
  have hm := congruent va h ha hb e
  have eq : d+1=r+3*((d+1)/3) := by omega
  let j := (d+1)/3
  refine ⟨x/a^j,?_⟩
  rw [e,show d+1=r+j*3 by dsimp [j]; omega,pow_add,pow_mul,div_pow]
  field_simp

#print axioms ramified
#print axioms congruent
#print axioms pencil_cube

end ThreeCubesResearch.MapThree
