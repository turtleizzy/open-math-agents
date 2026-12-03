import Mathlib

/-! A positive fixed-ratio point on a real tangent plane, including the near-axis bound. -/
namespace ThreeCubesResearch.PositiveTangentRatio

theorem plane_meets_ratio (n a b c r η : ℝ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hr : 0<r) (h₀ : n<(n/c)^3)
    (h₁ : (r*n/(a*r+b))^3+(n/(a*r+b))^3<n)
    (hη : (r+1)*n<η*(a*r+b)) :
    ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ x=r*y ∧ x+y<η ∧
      x^3+y^3+z^3=n ∧ a*x+b*y+c*z=n := by
  let A := a*r+b
  have hA : 0<A := by dsimp [A]; positivity
  let F := fun t : ℝ => (r*n*t/A)^3+(n*t/A)^3+(n*(1-t)/c)^3
  have hf : Continuous F := by dsimp [F]; fun_prop
  have lo : F 1<n := by simpa [F,A] using h₁
  have hi : n<F 0 := by simpa [F,A] using h₀
  obtain ⟨t,ht,hv⟩ := intermediate_value_Icc' (f:=F) (by norm_num : (0:ℝ)≤1)
    hf.continuousOn (show n∈Set.Icc (F 1) (F 0) from ⟨lo.le,hi.le⟩)
  have ht₀ : 0<t := lt_of_le_of_ne ht.1 (fun e => by subst t; linarith)
  have ht₁ : t<1 := lt_of_le_of_ne ht.2 (fun e => by subst t; linarith)
  refine ⟨r*n*t/A,n*t/A,n*(1-t)/c,by positivity,by positivity,by positivity,by ring,?_,hv,?_⟩
  · rw [← add_div, div_lt_iff₀ hA]
    change (r+1)*n<η*A at hη
    nlinarith only [hη,mul_pos (show 0<(r+1)*n by positivity) (sub_pos.2 ht₁)]
  · field_simp [hA.ne',hc.ne']
    dsimp [A]; ring

#print axioms plane_meets_ratio
end ThreeCubesResearch.PositiveTangentRatio
