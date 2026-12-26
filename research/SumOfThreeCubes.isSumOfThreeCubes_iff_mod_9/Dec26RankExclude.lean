import Dec26RankFlex
import RepeatedCoordinates

/-! A local test on the entire class of cubic pencils through the flex.
It can fail even at a level with an integral representation. -/
namespace ThreeCubesResearch.RankLine

theorem exclude {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : (p:ℤ) ∣ n)
    (hn3 : ¬(p:ℤ)^3 ∣ n) (ha : ∀ x y : ZMod p, 2*x^3+y^3=0 → x=0 ∧ y=0) :
    (∀ x : ℚ, x^3 ≠ n) ∧ ¬ Flex (n:ℚ) := by
  have h : ∀ x y : ℚ, 2*x^3+y^3 ≠ n := by
    intro x y he
    have hd : (x.den:ℤ)*y.den ≠ 0 :=
      mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
    apply RepeatedCoordinates.exclude hp hn hn3 ha (a:=x.num*y.den) (b:=y.num*x.den) hd
    have he' : 2*((x.num:ℚ)*y.den)^3+((y.num:ℚ)*x.den)^3=(n:ℚ)*((x.den:ℚ)*y.den)^3 := by
      rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
      linear_combination ((x.den:ℚ)*y.den)^3*he
    exact_mod_cast he'
  have hc : ∀ x : ℚ, x^3 ≠ n := fun x hx => h 0 x (by simpa using hx)
  refine ⟨hc,?_⟩
  intro hf
  obtain ⟨x,y,e⟩ := (flex_iff hc).mp hf
  exact h x y e

theorem example_twenty_one : (16:ℤ)^3+(-14)^3+(-11)^3=21 ∧ ¬ Flex 21 := by
  refine ⟨by norm_num,?_⟩
  simpa using (exclude (p:=7) (n:=21) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)).2

end ThreeCubesResearch.RankLine
