import Mathlib

/-! Integer lattice charts for triples in prescribed projective residue classes.
The definitions here concern the original sum of three cubes. -/
namespace ThreeCubesResearch.ProjectiveFermatResidueCharts

theorem lattice {d e x y z γ α β : ℤ} (cop : IsCoprime d e) :
    d ∣ x ∧ e ∣ z - γ*x ∧ e ∣ y - α*x ∧ d ∣ y - β*z ↔
    ∃ j A B : ℤ, x = d*j ∧ z = γ*x + e*A ∧ y = α*x + e*β*A + e*d*B := by
  constructor
  · rintro ⟨⟨j,hx⟩,⟨A,hz⟩,⟨C,hy⟩,⟨k,hw⟩⟩
    have prod : d ∣ e*(C - β*A) := by
      refine ⟨k - (α - β*γ)*j, ?_⟩
      linear_combination -hy + β*hz + hw - (α - β*γ)*hx
    obtain ⟨B,hB⟩ := cop.dvd_of_dvd_mul_left prod
    exact ⟨j,A,B,hx,by linear_combination hz,by linear_combination hy + e*hB⟩
  · rintro ⟨j,A,B,hx,hz,hy⟩
    exact ⟨⟨j,hx⟩,⟨A,by linear_combination hz⟩,
      ⟨β*A+d*B,by linear_combination hy⟩,
      ⟨(α-β*γ)*j+e*B,by linear_combination hy-β*hz+(α-β*γ)*hx⟩⟩

theorem chart_ratios {K : Type*} [Field K] (d e γ α β j A B : K)
    (hd : d ≠ 0) (hj : j ≠ 0) :
    let x := d*j
    let z := γ*x + e*A
    let y := α*x + e*β*A + e*d*B
    z/x = γ+(e/d)*(A/j) ∧ y/x = α+β*(e/d)*(A/j)+e*(B/j) := by
  dsimp
  constructor <;> field_simp <;> ring

theorem normalized_level {K : Type*} [Field K] (x y z n : K) (hx : x ≠ 0)
    (hn : x^3+y^3+z^3=n) : 1+(y/x)^3+(z/x)^3 = n/x^3 := by
  field_simp
  linear_combination hn

theorem shifted_ratio {K : Type*} [Field K] {m x₀ z₀ j a : K} (hm : m ≠ 0) :
    (z₀+m*a)/(x₀+m*j)=(a+z₀/m)/(j+x₀/m) := by
  have hz : a+z₀/m=(z₀+m*a)/m := by field_simp; ring
  have hx : j+x₀/m=(x₀+m*j)/m := by field_simp; ring
  rw [hz,hx]
  simp [div_div_div_cancel_right₀ hm]

theorem cusp_level {K : Type*} [CommRing K] (x y z : K) :
    (x+y)*((x+y)^2+3*(x-y)^2)+4*z^3=4*(x^3+y^3+z^3) := by ring

theorem cusp_content {g x y z l m k : ℤ} (primitive : l*x+m*y+k*z=1)
    (sum : g ∣ x+y) (diff : g ∣ x-y) (third : g ∣ z) : g ∣ 2 := by
  obtain ⟨u,hu⟩ := sum
  obtain ⟨v,hv⟩ := diff
  obtain ⟨w,hw⟩ := third
  exact ⟨(l+m)*u+(l-m)*v+2*k*w,by
    linear_combination (l+m)*hu+(l-m)*hv+2*k*hw-2*primitive⟩

theorem primitive_numerators {p d a b c n : ℤ} (prime : Prime p)
    (level : a^3+b^3+c^3=d^3*n) (cubefree : ¬p^3 ∣ n)
    (reduced : ¬(p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d)) :
    ¬(p ∣ a ∧ p ∣ b ∧ p ∣ c) := by
  rintro ⟨ha,hb,hc⟩
  have hd : ¬p ∣ d := fun h => reduced ⟨ha,hb,hc,h⟩
  have cop : IsCoprime p d := prime.coprime_iff_not_dvd.mpr hd
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw⟩ := hc
  have div : p^3 ∣ d^3*n := by
    refine ⟨u^3+v^3+w^3,?_⟩
    rw [←level,hu,hv,hw]
    ring
  exact cubefree ((cop.pow_left (m:=3)).pow_right.dvd_of_dvd_mul_left div)

end ThreeCubesResearch.ProjectiveFermatResidueCharts
