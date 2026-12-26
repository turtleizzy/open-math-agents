import QuadraticMixedCoordinate
import Mathlib.Data.Nat.Prime.Int

/-! A restriction on rational pairs obtained from the cyclic cubic form. -/
namespace ThreeCubesResearch.CyclicNorm

def form {R : Type*} [CommRing R] (a b : R) : R := a^3-9*a*b^2-9*b^3

theorem first_rotation {R : Type*} [CommRing R] (u v c : R) :
    (c*(u^3-3*u*v^2+v^3))^3+(c*(3*u^2*v-3*u*v^2))^3 =
      form (c*(u^2-u*v+v^2)*(u+v)) (-(c*(u^2-u*v+v^2))*v) := by
  unfold form
  ring

theorem second_rotation {R : Type*} [CommRing R] (u v c : R) :
    (-c*(3*u^2*v-3*u*v^2))^3+(c*(u^3-3*u*v^2+v^3-(3*u^2*v-3*u*v^2)))^3 =
      form (c*(u^2-u*v+v^2)*(u+v)) (-(c*(u^2-u*v+v^2))*u) := by
  unfold form
  ring

theorem companion (a b : ℚ) : ∃ x y : ℚ, x^3+y^3=form a b := by
  have hn : QuadraticMixedCoordinate.norm a b ≠ 0 ∨ (a=0 ∧ b=0) := by
    unfold QuadraticMixedCoordinate.norm
    by_cases h : b=0
    · by_cases g : a=0
      · exact Or.inr ⟨g,h⟩
      · left
        simpa [h] using pow_ne_zero 2 g
    · left
      nlinarith [sq_nonneg (2*a+3*b),sq_pos_of_ne_zero h]
  rcases hn with h|⟨rfl,rfl⟩
  · exact ⟨_,_,QuadraticMixedCoordinate.binary_identity a b h⟩
  · exact ⟨0,0,by norm_num [form]⟩

private theorem strip {n z a b d : ℤ} (h : n*(3*d)^3=form a b+(z*(3*d))^3) :
    ∃ u v : ℤ, a=3*u ∧ b=3*v ∧ n*d^3=form u v+(z*d)^3 := by
  unfold form at h
  have ha : 3 ∣ a^3 := ⟨9*n*d^3+3*a*b^2+3*b^3-9*z^3*d^3,by linear_combination -h⟩
  obtain ⟨u,rfl⟩ := Int.prime_three.dvd_of_dvd_pow ha
  have hb : 3 ∣ b^3 := ⟨u^3-u*b^2+z^3*d^3-n*d^3,by
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination h⟩
  obtain ⟨v,rfl⟩ := Int.prime_three.dvd_of_dvd_pow hb
  refine ⟨u,v,rfl,rfl,?_⟩
  unfold form
  apply mul_left_cancel₀ (show (27:ℤ) ≠ 0 by decide)
  linear_combination h

theorem cleared {n z a b d : ℤ} (hd : d ≠ 0) (hn : 3 ∣ n)
    (h : n*d^3=form a b+(z*d)^3) : 9 ∣ n := by
  by_cases ht : 3 ∣ d
  · obtain ⟨e,rfl⟩ := ht
    obtain ⟨u,v,_,_,he⟩ := strip h
    exact cleared (n:=n) (z:=z) (a:=u) (b:=v) (d:=e) (by omega) hn he
  have h₁ : 3 ∣ (a+z*d)^3 := by
    obtain ⟨m,hm⟩ := hn
    rw [hm] at h
    unfold form at h
    exact ⟨m*d^3+3*a*b^2+3*b^3+a*z*d*(a+z*d),by linear_combination -h⟩
  obtain ⟨r,hr⟩ := Int.prime_three.dvd_of_dvd_pow h₁
  have h₂ : 9 ∣ n*d^3 := by
    rw [h]
    unfold form
    exact ⟨3*r^3-a*z*d*r-a*b^2-b^3,by
      linear_combination ((a+z*d)^2+(a+z*d)*(3*r)+(3*r)^2-3*a*z*d)*hr⟩
  obtain ⟨m,hm⟩ := hn
  obtain ⟨k,hk⟩ := h₂
  rw [hm] at hk
  have h₃ : 3 ∣ m*d^3 := ⟨k,by
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination hk⟩
  have hm₃ := (Int.prime_three.dvd_mul.mp h₃).resolve_right
    (fun hc => ht (Int.prime_three.dvd_of_dvd_pow hc))
  omega
termination_by d.natAbs
decreasing_by omega

theorem rational_pair {n z : ℤ} {a b : ℚ} (hn : 3 ∣ n)
    (h : (n:ℚ)=form a b+(z:ℚ)^3) : 9 ∣ n := by
  have ea := (div_eq_iff (show (a.den:ℚ) ≠ 0 by exact_mod_cast a.den_ne_zero)).mp a.num_div_den
  have eb := (div_eq_iff (show (b.den:ℚ) ≠ 0 by exact_mod_cast b.den_ne_zero)).mp b.num_div_den
  have hd : (a.den:ℤ)*b.den ≠ 0 :=
    mul_ne_zero (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  apply cleared (a:=a.num*b.den) (b:=b.num*a.den) (z:=z) hd hn
  unfold form at h ⊢
  have eq : (n:ℚ)*((a.den:ℚ)*b.den)^3 =
      form ((a.num:ℚ)*b.den) ((b.num:ℚ)*a.den)+((z:ℚ)*(a.den*b.den))^3 := by
    rw [ea,eb,h]
    unfold form
    ring
  unfold form at eq
  exact_mod_cast eq

end ThreeCubesResearch.CyclicNorm
