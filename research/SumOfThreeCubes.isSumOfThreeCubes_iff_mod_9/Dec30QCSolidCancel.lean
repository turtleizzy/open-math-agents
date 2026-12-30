import Dec30QCSolidPole

/-! Recursive removal of the entire denominator under a primitive column hypothesis. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

variable {n x y z d : ℤ} {q a b c : Eis}

theorem cancel_column (p : ℤ) (hp : p ≠ 0)
    (h : Column (((p*d:ℤ):Eis)*q) a b c (p*x) (p*y) (p*z)) :
    Column ((d:Eis)*q) a b c x y z := by
  have hβ : beta (p*y) (p*z)=(p:Eis)*beta y z := by
    apply QuadraticAlgebra.ext <;> simp [beta]
  have h₁ := h.orth
  have h₂ := h.wedge
  rw [hβ,star_mul,star_intCast] at h₁ h₂
  push_cast at h₁ h₂
  have hp' : (p:Eis) ≠ 0 := Int.cast_ne_zero.mpr hp
  exact ⟨h.iso,by apply mul_left_cancel₀ hp'; linear_combination h₁,
    by apply mul_left_cancel₀ hp'; linear_combination h₂⟩

theorem clear {n x y z d : ℤ} {q a b c : Eis} (hd : 0 < d) (hd3 : ¬3 ∣ d) (he : d ∣ y+z)
    (hn : x^3+y^3+z^3=d^3*n) (hv : Column ((d:Eis)*q) a b c x y z)
    (hc : c ≠ 0) (h : Clean a c) : d ∣ x ∧ d ∣ y ∧ d ∣ z := by
  by_cases hd1 : d=1
  · simp [hd1]
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show d.natAbs ≠ 1 by omega)
  have pd' : (p:ℤ) ∣ d := Int.natCast_dvd.mpr pd
  have hp3 : p ≠ 3 := by rintro rfl; exact hd3 pd'
  have px : (p:ℤ) ∣ x := by
    apply (prime hp).dvd_of_dvd_pow (n:=3)
    rw [show x^3=d^3*n-(y+z)*(y^2-y*z+z^2) by linear_combination hn]
    exact dvd_sub (dvd_mul_of_dvd_left (pd'.trans (dvd_pow_self _ (by decide))) _)
      (dvd_mul_of_dvd_left (pd'.trans he) _)
  have py : (p:ℤ) ∣ y := by
    by_contra e
    exact h p hp (pole hp hp3 hv hc (pd'.trans he) px pd' e)
  have pz : (p:ℤ) ∣ z := by simpa using dvd_sub (pd'.trans he) py
  obtain ⟨d₁,rfl⟩ := pd'
  obtain ⟨x₁,rfl⟩ := px
  obtain ⟨y₁,rfl⟩ := py
  obtain ⟨z₁,rfl⟩ := pz
  have hp₁ : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have hp₀ : (p:ℤ) ≠ 0 := by omega
  have hd₁ : 0 < d₁ := pos_of_mul_pos_right hd (by omega)
  have he₁ : d₁ ∣ y₁+z₁ := by
    obtain ⟨u,hu⟩ := he
    exact ⟨u,by apply mul_left_cancel₀ hp₀; linear_combination hu⟩
  have hn₁ : x₁^3+y₁^3+z₁^3=d₁^3*n := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hp₀)
    linear_combination hn
  obtain ⟨dx,dy,dz⟩ := clear hd₁ (fun e => hd3 (dvd_mul_of_dvd_right e _)) he₁ hn₁
    (cancel_column _ hp₀ hv) hc h
  exact ⟨mul_dvd_mul_left _ dx,mul_dvd_mul_left _ dy,mul_dvd_mul_left _ dz⟩
termination_by d.natAbs
decreasing_by
  have : d₁ < (p:ℤ)*d₁ := by simpa using mul_lt_mul_of_pos_right hp₁ hd₁
  omega

#print axioms cancel_column
#print axioms clear

end Flag.Solid

end ThreeCubesResearch.QC
