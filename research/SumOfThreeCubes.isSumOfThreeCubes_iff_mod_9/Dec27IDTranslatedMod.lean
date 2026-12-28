import Dec27IDTranslated

/-! Modulo nine, a translated pair can reach only cube classes. -/

namespace ThreeCubesResearch.IDTranslated

open EisensteinResidual QuadraticAlgebra

def cross (A C : Eis) := A.re*A.im*(A.im*C.re+A.re*C.im)

theorem ell_cube (A C : Eis) :
    ell (A^3*C) = (ell A)^3*ell C - 9*cross A C := by
  simp [ell,cross,pow_succ,re_mul,im_mul]
  ring

theorem cube_difference {a b : ℤ} (h : 3 ∣ a^3-b^3) : 9 ∣ a^3-b^3 := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨k,hk⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ (a-b)^3 from
    ⟨d-a*b*(a-b),by linear_combination hd⟩)
  rw [show a=b+3*k by omega]
  exact ⟨k*(b^2+3*b*k+3*k^2), by ring⟩

variable {A B C : Eis} {S n : ℤ}

theorem forced (h : ell (A^3*C-B^3*C)=3) : 3 ∣ ell C := by
  have he : ((ell A)^3 - (ell B)^3)*ell C=3+9*(cross A C-cross B C) := by
    have h' : ell (A^3*C)-ell (B^3*C)=3 := by
      simp [ell] at h ⊢
      linear_combination h
    rw [ell_cube,ell_cube] at h'
    linear_combination h'
  rcases Int.prime_three.dvd_mul.mp (show 3 ∣ ((ell A)^3 - (ell B)^3)*ell C by omega)
    with h1|h2
  · have h9 := dvd_mul_of_dvd_left (cube_difference h1) (ell C)
    omega
  exact h2

theorem norm_forced (h : ell (A^3*C-B^3*C)=3) : 3 ∣ C.norm := by
  obtain ⟨d,hd⟩ := forced h
  rw [norm_formula]
  unfold ell at hd
  exact ⟨3*d^2-C.re*C.im, by linear_combination (C.re+C.im+3*d)*hd⟩

theorem mod_nine (h : ell (A^3*C-B^3*C)=3)
    (hn : n=S^3-C.norm*(ell (B^3*C)+3)) : 9 ∣ S^3-n := by
  obtain ⟨d,hd⟩ := forced h
  obtain ⟨e,he⟩ := norm_forced h
  rw [hn,he,ell_cube,hd]
  exact ⟨e*((ell B)^3*d-3*cross B C+1), by ring⟩

#print axioms forced
#print axioms norm_forced
#print axioms mod_nine

end ThreeCubesResearch.IDTranslated
