import Dec27CRHessianDigit
import Dec27CRSplitCRT

/-! Choosing the auxiliary cube base by local calculations. -/
namespace ThreeCubesResearch.CRHessian.Chart
open CRSplit

variable {m b y : ℤ} {l : ℕ}

theorem three_class (m : ℤ) :
    ∃ b : ℤ, ¬3∣b ∧ Seed (m*b^3) := by
  by_cases d : 3∣m
  · rcases (show m%9=0 ∨ m%9=6 ∨ (-m)%9=6 by omega) with h|h|h
    · exact ⟨1,by decide,by simp only [one_pow,mul_one]; exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact ⟨1,by decide,by simp only [one_pow,mul_one]; exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
    · exact ⟨-1,by decide,by norm_num; exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  have h : ∃ (a y : ℤ), (a=1 ∨ a= -1) ∧ (y=1 ∨ y=7 ∨ y=13) ∧ 9∣m*a^3-y := by
    rcases (show m%9=1 ∨ m%9=2 ∨ m%9=4 ∨ m%9=5 ∨ m%9=7 ∨ m%9=8 by omega)
      with e|e|e|e|e|e
    · exact ⟨1,1,by simp,by simp,by norm_num;omega⟩
    · exact ⟨-1,7,by simp,by simp,by norm_num;omega⟩
    · exact ⟨1,13,by simp,by simp,by norm_num;omega⟩
    · exact ⟨-1,13,by simp,by simp,by norm_num;omega⟩
    · exact ⟨1,7,by simp,by simp,by norm_num;omega⟩
    · exact ⟨-1,1,by simp,by simp,by norm_num;omega⟩
  obtain ⟨a,y,ea,ey,root⟩ := h
  obtain ⟨b,hb⟩ := CubicReturn.Line.cube_three m y a (by
    rcases ea with rfl|rfl <;> simpa using d) root 7
  have hb' : m*b^3 ≡ y [ZMOD 2187] := Int.modEq_iff_dvd.mpr (by
    rw [←neg_sub]
    exact dvd_neg.mpr hb)
  refine ⟨b,?_,?_⟩
  · intro d3
    have e := (hb'.of_dvd (show (3:ℤ)∣2187 by decide)).dvd_iff.mp
      (dvd_mul_of_dvd_right (dvd_pow d3 (by decide)) m)
    omega
  · rcases ey with rfl|rfl|rfl <;> unfold Seed <;> tauto

theorem zero_g (f : ℤ) : g f 0=f^2+3*f+9 := by unfold g p q c k;ring

theorem signed (m : ℤ) (hl : l.Prime) (hne : l≠3) :
    ∃ b : ℤ, ¬(l:ℤ)∣b ∧ ¬(l:ℤ)∣g (m*b^3) 0 := by
  have hg : ¬(l:ℤ)∣g m 0 ∨ ¬(l:ℤ)∣g (-m) 0 := by
    by_contra! h
    have h54 : (l:ℤ)∣54 := by
      have e := dvd_sub (dvd_mul_of_dvd_right h.1 (3-m))
        (dvd_mul_of_dvd_right h.2 (-(3+m)))
      rw [zero_g,zero_g,show (3-m)*(m^2+3*m+9) - (-(3+m))*((-m)^2+3*(-m)+9) = 54 by ring] at e
      exact e
    have d : l∣2*3^3 := by exact_mod_cast h54
    rcases hl.dvd_mul.mp d with e|e
    · have h2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp e
      subst l
      have e₁ : 2∣m*(m+1) := by simpa [mul_comm] using Int.two_dvd_mul_add_one m
      have e₂ := h.1
      rw [zero_g] at e₂
      change (2:ℤ) ∣ m^2+3*m+9 at e₂
      have : (2:ℤ)∣9 := by
        simpa only [show (m^2+3*m+9)-m*(m+1)-2*m=9 by ring] using
          dvd_sub (dvd_sub e₂ e₁) (dvd_mul_right (2:ℤ) m)
      omega
    exact hne ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow e))
  have nz : ¬ (l:ℤ) ∣ 1 := by exact_mod_cast hl.not_dvd_one
  rcases hg with h|h
  · exact ⟨1,nz,by simpa using h⟩
  exact ⟨-1,by simpa using nz,by simpa using h⟩

theorem seed_congr (e : b ≡ y [ZMOD 2187]) (h : Seed (m*y^3)) :
    Seed (m*b^3) := by
  have eq := (e.pow 3).mul_left m
  unfold Seed Int.ModEq at *
  omega

#print axioms three_class
#print axioms signed
#print axioms seed_congr
end ThreeCubesResearch.CRHessian.Chart
