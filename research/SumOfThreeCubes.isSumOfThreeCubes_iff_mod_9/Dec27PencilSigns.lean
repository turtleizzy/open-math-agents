import Dec27PencilCriterion

/-! A uniform finite alternative for putting any nonzero level in the square-test range. -/
namespace ThreeCubesResearch.QuarticPencil

def Near (n : ℤ) : Prop :=
  ∃ a b c : ℤ, a^3+b^3+c^3=n ∧ |a| ≤ 64*n^2 ∧ |b| ≤ 64*n^2 ∧ |c| ≤ 64*n^2

def Far (n : ℤ) : Prop :=
  ∃ a b c : ℤ, a^3+b^3+c^3=n ∧ b ≤ 0 ∧ c ≤ b ∧ 0 < a+c ∧ 8*n^2 < a+b

variable {a b c n : ℤ}

theorem Near.neg (h : Near n) : Near (-n) := by
  obtain ⟨x,y,z,hx,ha,hb,hc⟩ := h
  refine ⟨-x,-y,-z, by linarith only [hx],?_⟩
  simpa only [abs_neg,neg_sq] using And.intro ha (And.intro hb hc)

theorem sorted (hn : n≠0) (h : a^3+b^3+c^3=n) (hb : b ≤ 0) (hc : c ≤ b) :
    Near n ∨ Far n := by
  have hsmall : |n| ≤ n^2 := by
    have h1 := Int.one_le_abs hn
    nlinarith [sq_abs n]
  have hsq : 1 ≤ n^2 := by linarith [Int.one_le_abs hn]
  have hbc : b^3 ≤ 0 := by linarith only [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg b)]
  rcases lt_trichotomy (a+c) 0 with hlt | heq | hgt
  · have hp : 0 ≤ a^2-a*c+c^2 := by
      linarith only [sq_nonneg a,sq_nonneg c,sq_nonneg (a-c)]
    have h1 : a^2+c^2 ≤ 2*n^2 := by
      linarith only [mul_le_mul_of_nonneg_right (show a+c ≤ -1 by omega) hp,
        h,hbc,sq_nonneg (a-c),neg_le_abs n,hsmall]
    have ha : |a| ≤ 64*n^2 := by
      linarith only [sq_nonneg (|a|-1),sq_abs a,sq_nonneg c,hsq,h1]
    have hz : |c| ≤ 64*n^2 := by
      linarith only [sq_nonneg (|c|-1),sq_abs c,sq_nonneg a,hsq,h1]
    have hz' := abs_le.mp hz
    exact Or.inl ⟨a,b,c,h,ha,abs_le.mpr (by constructor <;> omega),hz⟩
  · have hm : b^3=n := by rw [show c= -a by omega] at h; linarith
    have hi : |b| ≤ 64*n^2 := by
      have hh : |b|^3=|n| := by rw [←hm,abs_pow]
      have h1 : |b| ≤ |b|^3 := by
        have hnz : b≠0 := by rintro rfl; simp at hm; omega
        simpa using pow_le_pow_right₀ (Int.one_le_abs hnz) (by decide : 1 ≤ 3)
      linarith
    exact Or.inl ⟨0,b,0,by simpa using hm,by simp [show 0 ≤ 64*n^2 by positivity],hi,
      by simp [show 0 ≤ 64*n^2 by positivity]⟩
  · by_cases he : a ≤ 64*n^2
    · exact Or.inl ⟨a,b,c,h,abs_le.mpr (by constructor <;> omega),
        abs_le.mpr (by constructor <;> omega),abs_le.mpr (by constructor <;> omega)⟩
    right
    refine ⟨a,b,c,h,hb,hc,hgt,?_⟩
    by_contra hh
    have h1 : (7*a)^3 ≤ (-8*b)^3 :=
      pow_le_pow_left₀ (by omega) (by omega) _
    have h2 : (7*a)^3 ≤ (-8*c)^3 :=
      pow_le_pow_left₀ (by omega) (by omega) _
    have h3 : a ≤ a^3 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ a by omega) (by decide : 1 ≤ 3)
    linarith only [h,h1,h2,h3,neg_le_abs n,hsmall,lt_of_not_ge he,hsq]

#print axioms sorted

end ThreeCubesResearch.QuarticPencil
