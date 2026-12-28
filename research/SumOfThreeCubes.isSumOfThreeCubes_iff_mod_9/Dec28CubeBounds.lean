import Dec28CubePoly

/-! Growth of the two factors and the second order correction. -/
namespace ThreeCubesResearch.CubeFactor

variable {u a : ℤ}

theorem layer_bound (hu : 1≤u) :
    10≤arg u ∧ u≤layer u ∧ arg u ^ 4 ≤ 729*layer u := by
  have ha : 10 ≤ arg u := by unfold arg; norm_num; omega
  let t := arg u
  have e : t^4 ≤ 729*layer u := by
    rw [←layer_eq]
    change t^4 ≤ H t
    have m : 0 ≤ (7*t-60)*t^3 := by
      have h1 : 0≤7*t-60 := by unfold t;omega
      have h2 : 0≤t := by unfold t;omega
      positivity
    have n : 0 ≤ (258*t-557)*t := by
      have h1 : 0≤258*t-557 := by unfold t;omega
      have h2 : 0≤t := by unfold t;omega
      positivity
    unfold H
    linarith
  refine ⟨ha,?_,e⟩
  have hm : 729*u≤t := by unfold t arg;norm_num;omega
  have hr : t≤t^4 := by
    have ht : 1≤t := by omega
    exact le_self_pow₀ ht (by decide)
  omega

theorem coefficient_bounds (ha : 10≤a) :
    0≤ -first a ∧ -first a≤672*a^3 ∧ 14113≤ -second a ∧ -second a≤9220*a^3 := by
  have ht : 100 ≤ a^2 := by nlinarith
  have t : 0≤(a-10)*a^2 := mul_nonneg (by omega) (sq_nonneg a)
  unfold first P second
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem expanded_bound (hu : 1≤u) :
    1 ≤ -expandRoot u ∧ -expandRoot u ≤ 10000*arg u^3*layer u^2 := by
  obtain ⟨ha,hr,_⟩ := layer_bound hu
  obtain ⟨hp,hp',hq,hq'⟩ := coefficient_bounds ha
  have hl : 1 ≤ layer u := le_trans hu hr
  have h2 : layer u ≤ layer u ^ 2 := le_self_pow₀ hl (by decide)
  have f : -first (arg u) * layer u ≤ 672 * arg u^3 * layer u^2 := by
    gcongr
  have g : -second (arg u) * layer u^2 ≤ 9220 * arg u^3 * layer u^2 :=
    mul_le_mul_of_nonneg_right hq' (sq_nonneg _)
  have e : 14113*1 ≤ -second (arg u) * layer u ^ 2 :=
    mul_le_mul hq (le_trans hl h2) (by decide) (by omega)
  have h : 0 ≤ -first (arg u)*layer u := mul_nonneg hp (by omega)
  have hm : 0≤arg u ^ 3*layer u^2 := by positivity
  unfold expandRoot
  dsimp only
  constructor <;> linarith

end ThreeCubesResearch.CubeFactor
