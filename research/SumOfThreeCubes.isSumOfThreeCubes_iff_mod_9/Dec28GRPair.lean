import Dec28GRPrime
import Dec28GRCriterion

/-!
Every sufficiently tall representation has at least one pair with
both large sum and nonintegral trace, outside the two exceptional
families that already have immediate representations.
-/

namespace ThreeCubesResearch.GRGap

variable {n x y z H : ℤ}

private theorem pair_estimate (hx : |x|≤H) (hy : |y|≤H) (h : 16*|x+y|≤H) :
    16*|x^3+y^3|≤3*H^3 := by
  have hp := (abs_nonneg x).trans hx
  have h₁ : x^2≤H^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h₂ : y^2≤H^2 := by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have h₃ : 0≤x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have h₄ : x^2-x*y+y^2≤3*H^2 := by nlinarith [sq_nonneg (x+y)]
  rw [show x^3+y^3=(x+y)*(x^2-x*y+y^2) by ring,abs_mul,abs_of_nonneg h₃]
  linarith only [mul_le_mul h h₄ h₃ hp]

theorem two_small (hn : n=x^3+y^3+z^3)
    (hx : |x|≤H) (hy : |y|≤H) (hz : |z|≤H)
    (hm : H=|x| ∨ H=|y| ∨ H=|z|) (hb : 64*|n|<H)
    (h₁ : 16*|x+y|≤H) (h₂ : 16*|x+z|≤H) : False := by
  have hp := lt_of_le_of_lt (show 0≤64*|n| by positivity) hb
  have t₁ : |y|≤|x+y|+|x| := by
    simpa using abs_sub_le (x+y) 0 x
  have t₂ : |z|≤|x+z|+|x| := by
    simpa using abs_sub_le (x+z) 0 x
  have t₃ : 3*H≤4*|x| := by omega
  have t₄ := pow_le_pow_left₀ (by positivity : 0≤3*H) t₃ 3
  have t₅ := pow_le_pow_right₀ (show 1≤H from hp) (show 1≤3 by decide)
  have t₆ : |x^3|≤|x^3+y^3|+|x^3+z^3|+|n| := by
    have h := abs_add_le (x^3+y^3+(x^3+z^3)) (-n)
    rw [abs_neg,show x^3+y^3+(x^3+z^3)+ -n=x^3 by linear_combination -hn] at h
    linarith only [h,abs_add_le (x^3+y^3) (x^3+z^3)]
  rw [abs_pow x] at t₆
  linarith only [t₆,t₄,t₅,hb,hp,pair_estimate hx hy h₁,pair_estimate hx hz h₂]

def Wide (n H x y : ℤ) : Prop :=
  H<16*|x+y| ∧ ¬n∣3*((x+y)*(x-y)^2)

private theorem split (hn : n=x^3+y^3+z^3)
    (hx : |x|≤H) (hy : |y|≤H) (hz : |z|≤H)
    (hm : H=|x| ∨ H=|y| ∨ H=|z|) (hb : 64*|n|<H) (h : ¬Exceptional n) :
    (H<16*|x+y| ∨ H<16*|x+z|) ∧
    (¬n∣3*((x+y)*(x-y)^2) ∨ ¬n∣3*((x+z)*(x-z)^2)) := by
  constructor
  · by_contra! e
    exact two_small hn hx hy hz hm hb e.1 e.2
  · by_contra! e
    exact h (two_pairs hn e.1 e.2)

private theorem triangle {a b c d e f : Prop}
    (ab : a ∨ b) (de : d ∨ e) (ac : a ∨ c) (df : d ∨ f) (bc : b ∨ c) (ef : e ∨ f) :
    (a ∧ d) ∨ (b ∧ e) ∨ (c ∧ f) := by
  by_cases h : a
  · by_cases k : d
    · exact Or.inl ⟨h,k⟩
    rcases bc with t|t
    · exact Or.inr (Or.inl ⟨t,de.resolve_left k⟩)
    · exact Or.inr (Or.inr ⟨t,df.resolve_left k⟩)
  rcases ef with t|t
  · exact Or.inr (Or.inl ⟨ab.resolve_left h,t⟩)
  · exact Or.inr (Or.inr ⟨ac.resolve_left h,t⟩)

theorem wide (hn : n=x^3+y^3+z^3)
    (hx : |x|≤H) (hy : |y|≤H) (hz : |z|≤H)
    (hm : H=|x| ∨ H=|y| ∨ H=|z|) (hb : 64*|n|<H) (h : ¬Exceptional n) :
    Wide n H x y ∨ Wide n H x z ∨ Wide n H y z := by
  obtain ⟨a,b⟩ := split hn hx hy hz hm hb h
  obtain ⟨c,d⟩ := split (n:=n) (by linear_combination hn) hy hx hz (by omega) hb h
  obtain ⟨e,f⟩ := split (n:=n) (by linear_combination hn) hz hx hy (by omega) hb h
  rw [add_comm y x] at c d
  rw [show (y-x)^2=(x-y)^2 by ring] at d
  rw [add_comm z x,add_comm z y] at e f
  rw [show (z-x)^2=(x-z)^2 by ring,show (z-y)^2=(y-z)^2 by ring] at f
  exact triangle a b c d e f

#print axioms two_small
#print axioms wide

end ThreeCubesResearch.GRGap
