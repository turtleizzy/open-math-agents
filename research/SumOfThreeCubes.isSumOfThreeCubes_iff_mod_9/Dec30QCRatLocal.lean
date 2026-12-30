import Dec30QCRatDen

/-! Local restrictions on the two separated denominators. -/
namespace ThreeCubesResearch.QC

namespace Center

private theorem signed_cube (u : ℤ) :
    u^3%9=0 ∨ u^3%9=1 ∨ u^3%9=8 := by
  have h₀ : ∀ x : Fin 9, (x.val:ℤ)^3%9=0 ∨ (x.val:ℤ)^3%9=1 ∨ (x.val:ℤ)^3%9=8 :=
    by decide
  have h := h₀ ⟨(u%9).toNat,by omega⟩
  dsimp only at h
  have hu : u%9 ≡ u [ZMOD 9] := Int.emod_emod _ _
  have hw : (u%9)^3%9=u^3%9 := hu.pow 3
  rw [Int.toNat_of_nonneg (by omega),hw] at h
  exact h

namespace Data

variable {n p b c d k v w y u : ℤ}

theorem common (hi : Data n p b c d k v w y u) {e : ℤ} (he : e ∣ d) (hm : e ∣ b*c) :
    e ∣ 2 := by
  apply (show IsCoprime e (p^2) from (hi.pd.symm.of_isCoprime_of_dvd_left he).pow_right
    ).dvd_of_dvd_mul_right
  rw [show 2*p^2=d^3*v-b*c*(3*k) by linear_combination hi.level]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow he (by decide : 3 ≠ 0)) _)
    (dvd_mul_of_dvd_left hm _)

theorem d3 (hi : Data n p b c d k v w y u) : ¬3 ∣ d := by
  intro he
  have hp := hi.pd.symm.of_isCoprime_of_dvd_left he
  have h : (3:ℤ) ∣ 2 := by
    apply (show IsCoprime 3 (p^2) from hp.pow_right).dvd_of_dvd_mul_right
    rw [show 2*p^2=d^3*v-3*(b*c*k) by linear_combination hi.level]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow he (by decide : 3 ≠ 0)) _) (dvd_mul_right _ _)
  norm_num at h

theorem c3 (hi : Data n p b c d k v w y u) : ¬3 ∣ c := by
  rintro ⟨e,he⟩
  have hp : ¬3 ∣ p := fun h => Int.prime_three.not_isUnit (hi.pc.isUnit_of_dvd' h ⟨e,he⟩)
  have hp' : p^3%9 ≠ 0 := by
    intro h
    apply hp
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    omega
  have h : (d*b)^3=2*p^3+9*(3*n*(d*e)^3+p*b*e*k) := by
    obtain ⟨h,_,_,_⟩ := hi.equations
    rw [he] at h
    linear_combination h
  have h₁ := signed_cube p
  have h₂ := signed_cube (d*b)
  omega

#print axioms common
#print axioms d3
#print axioms c3

end Data

end Center

end ThreeCubesResearch.QC
