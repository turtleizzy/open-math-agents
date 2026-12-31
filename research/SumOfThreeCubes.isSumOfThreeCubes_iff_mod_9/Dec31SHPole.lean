import Dec31SHStrip

/-! At a denominator prime the shared digits and polar equation force a strict increase of the order of the complementary sum. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


theorem mixed_cube (c₀ : m ∣ b^3+c^3) (l : m ∣ b^2*y+c^2*z) :
    m ∣ (y^3+z^3)*(b^2)^3 := by
  obtain ⟨i,e⟩ := c₀
  obtain ⟨j,f⟩ := l
  refine ⟨j*((b^2*y)^2-b^2*y*(c^2*z)+(c^2*z)^2)+i*((b^3-c^3)*z^3),?_⟩
  linear_combination (b^3-c^3)*z^3*e + ((b^2*y)^2-b^2*y*(c^2*z)+(c^2*z)^2)*f

theorem pole (hp : Nat.Prime p) (c₀ : ¬(p:ℤ)^(3*(s+1)) ∣ n)
    (l : (p:ℤ)^(s+1) ∣ x-a) (v : (p:ℤ)^w ∣ n-a^3) (u : (p:ℤ)^w ∣ n-x^3)
    (d₀ : (p:ℤ) ∣ d) (b₀ : ¬(p:ℤ) ∣ b)
    (level : (p:ℤ)^(w+1) ∣ b^3+c^3-d^3*(n-a^3))
    (plane : (p:ℤ)^(w+1) ∣ b^2*y+c^2*z-d^2*(n-a^2*x))
    (row : (p:ℤ)^(w+1) ∣ (n-x^3)-(y^3+z^3)) :
    (p:ℤ)^(w+1) ∣ n-x^3 := by
  have h := polar_order hp c₀ l v u
  obtain ⟨i,e⟩ := d₀
  rw [e] at level plane
  have g : (p:ℤ)^(w+1) ∣ d^3*(n-a^3) := by
    rw [pow_succ']
    exact mul_dvd_mul ((show (p:ℤ) ∣ d from ⟨i,e⟩).trans (dvd_pow_self d (by decide))) v
  rw [e] at g
  have f : (p:ℤ)^(w+1) ∣ (p*i)^2*(n-a^2*x) := by
    rw [pow_succ',show (p*i)^2*(n-a^2*x)=i^2*((p:ℤ)*(p*(n-a^2*x))) by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ h) _
  have r := mixed_cube
    (show (p:ℤ)^(w+1) ∣ b^3+c^3 by simpa using dvd_add level g)
    (show (p:ℤ)^(w+1) ∣ b^2*y+c^2*z by simpa using dvd_add plane f)
  have t : ¬ (p:ℤ) ∣ (b^2)^3 := fun j =>
    b₀ ((nat_prime hp).dvd_of_dvd_pow ((nat_prime hp).dvd_of_dvd_pow j))
  simpa using dvd_add row ((nat_prime hp).pow_dvd_of_dvd_mul_right _ t r)

#print axioms pole

end
end ThreeCubesResearch.Shared
