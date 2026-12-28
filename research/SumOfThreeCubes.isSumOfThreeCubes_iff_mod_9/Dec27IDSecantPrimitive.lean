import Dec27IDSecantLevel

/-! Both rational abscissas have their full indicated denominator,
and the integral point is primitive. -/
namespace ThreeCubesResearch.ID.Secant

variable {a c d V s A B C D n : ℤ}

theorem Parameters.gap (h : Parameters a c d V s A B C D) :
    A*c^2-3*C*a^2= -2 := by linear_combination -h.first+h.second

theorem Parameters.reduced (h : Parameters a c d V s A B C D) (ho : Odd (a*c)) :
    IsCoprime A (3*a^2) ∧ IsCoprime C (c^2) := by
  have h₂ : IsCoprime (3*a^2*c^2) 2 :=
    odd_coprime (by rw [show 3*a^2*c^2=3*(a*c)^2 by ring]
                    exact (show Odd (3:ℤ) from ⟨1,rfl⟩).mul ho.pow)
  constructor
  · obtain ⟨x,y,hx⟩ := h₂.of_mul_left_left
    exact ⟨-y*c^2,x+y*C,by linear_combination hx-y*h.gap⟩
  · obtain ⟨x,y,hx⟩ := h₂.of_mul_left_right
    exact ⟨3*y*a^2,x-y*A,by linear_combination hx-y*h.gap⟩

theorem Parameters.coprime (h : Parameters a c d V s A B C D)
    (hd : Odd d) (he : 4*C^3-3*d*D^2=c^6*(4*n+d^3)) :
    IsCoprime d n := by
  have h₄ : IsCoprime d 4 := (show IsCoprime d (2^2) from (odd_coprime hd).pow_right)
  have hv : IsCoprime d V := by
    obtain ⟨x,y,hx⟩ := h₄
    exact ⟨x+y*s,-3*y*(V-2),by linear_combination hx+y*h.norm⟩
  rw [h.second] at hv
  have hC : IsCoprime d (4*C^3) := h₄.mul_right hv.of_mul_right_right.pow_right
  obtain ⟨x,y,hx⟩ := hC
  exact ⟨x+y*(3*D^2+c^6*d^2),4*y*c^6,by linear_combination hx-y*he⟩

theorem primitive {x y z : ℤ} (hd : IsCoprime d n) (hs : x+y= -d)
    (hl : x^3+y^3+z^3=n) :
    ∀ g : ℤ, g∣x → g∣y → g∣z → g∣1 := by
  intro g hx hy hz
  have h₁ : g∣d := dvd_neg.mp (hs ▸ dvd_add hx hy : g∣-d)
  have h₂ : g∣n := by
    rw [←hl]
    exact dvd_add (dvd_add (dvd_pow hx (by decide)) (dvd_pow hy (by decide)))
      (dvd_pow hz (by decide))
  exact (hd.isUnit_of_dvd' h₁ h₂).dvd

theorem Parameters.output (h : Parameters a c d V s A B C D)
    (hd : Chosen a c d) (hc : IsCoprime (3*a) c) (ho : Odd (a*c)) (ht : a*c≠0)
    (h₁ : 4*A^3-d*B^2=27*a^6*(4*n+d^3)) (h₂ : 4*C^3-3*d*D^2=c^6*(4*n+d^3)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ x+y= -d ∧
      ∀ g : ℤ, g∣x → g∣y → g∣z → g∣1 := by
  have hp : Prime (A*c^2-3*C*a^2) := h.gap.symm ▸ Int.prime_two.neg
  have hu : IsCoprime (A*c^2-3*C*a^2) (3*a*c*d) := by
    rw [h.gap,mul_assoc (3:ℤ) a c]
    exact (odd_coprime (((show Odd (3:ℤ) from ⟨1,rfl⟩).mul ho).mul hd.odd)).symm.neg_left
  obtain ⟨x,y,z,he,hs⟩ := prime_gap ht ho hd.odd hc h₁ h₂ hp hu
  exact ⟨x,y,z,he,hs,primitive (h.coprime hd.odd h₂) hs he⟩

#print axioms Parameters.reduced
#print axioms Parameters.coprime
#print axioms Parameters.output

end ThreeCubesResearch.ID.Secant
