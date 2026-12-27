import Dec27DicksonDirection

/-! Moving two real limits by cubes with a common square denominator. -/
namespace ThreeCubesResearch.Unscaled
open Filter Topology

private theorem real_cube (x : ℝ) : ∃ a : ℝ, a^3=x := by
  have ct : Continuous (fun a : ℝ => a^3) := by fun_prop
  have ht : Tendsto (fun a : ℝ => a^3) atTop atTop := tendsto_pow_atTop (by decide)
  have hb : Tendsto (fun a : ℝ => a^3) atBot atBot := by
    have j := tendsto_neg_atTop_atBot.comp (ht.comp tendsto_neg_atBot_atTop)
    exact j.congr (fun x => by simp only [Function.comp_apply]; ring)
  exact ct.surjective ht hb x

theorem dense {K x y : ℝ} (hk : K≠0) {U : Set (ℝ × ℝ)}
    (hu : IsOpen U) (hz : (x,y) ∈ U) :
    ∃ j a b : ℤ, j≠0 ∧ (K*((a:ℝ)/j^2)^3,K*((b:ℝ)/j^2)^3) ∈ U := by
  let F (p : ℝ × ℝ) := (K*p.1^3,K*p.2^3)
  have ct : Continuous F := by unfold F;fun_prop
  obtain ⟨A,hA⟩ := real_cube (x/K)
  obtain ⟨B,hB⟩ := real_cube (y/K)
  have e : (A,B) ∈ F ⁻¹' U := by
    change (K*A^3,K*B^3) ∈ U
    rwa [hA,hB,mul_div_cancel₀ _ hk,mul_div_cancel₀ _ hk]
  have dr : DenseRange (fun r : ℚ => (r:ℝ)) := Rat.denseRange_cast
  obtain ⟨⟨a,b⟩,h⟩ := (dr.prodMap dr).exists_mem_open (hu.preimage ct) ⟨_,e⟩
  let j : ℤ := a.den*b.den
  have aj : (a.den:ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have bj : (b.den:ℝ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  refine ⟨j,a.num*b.den*j,b.num*a.den*j,?_,?_⟩
  · exact mul_ne_zero (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  have r : (↑(a.num*b.den*j):ℝ)/j^2=a := by
    rw [Rat.cast_def]
    unfold j
    push_cast
    field_simp
  have s : (↑(b.num*a.den*j):ℝ)/j^2=b := by
    rw [Rat.cast_def]
    unfold j
    push_cast
    field_simp
  rw [r,s]
  exact h

#print axioms dense
end ThreeCubesResearch.Unscaled
