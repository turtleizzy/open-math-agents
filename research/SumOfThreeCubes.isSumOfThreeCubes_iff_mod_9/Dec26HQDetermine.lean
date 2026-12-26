import Dec26HQLead

/-! The first six terms of the sextic are forced by the quartic. -/
namespace ThreeCubesResearch.QuarticTrace
open Polynomial

noncomputable def approxW (a b c : ℚ) : ℚ[X] :=
  X^6+C (3*a)*X^4+C (3*b/2)*X^3+C (3*a^2+3*c/2)*X^2+
    C (3*a*b/2)*X+C (a^3+3*a*c/2+3*b^2/8)

theorem approx_eval (a b c t : ℚ) :
    (approxW a b c).eval t=long a b c 0 t := by
  simp only [approxW,eval_add,eval_mul,eval_pow,eval_X,eval_C,long]
  ring

private theorem square_bound {a b c e f l j m : ℚ} {W : ℚ[X]}
    (h : ∀ t, (W.eval t)^2+3*short e f l j t^2=base a b c t^3+m) :
    (W^2-approxW a b c ^ 2).natDegree ≤ 6 := by
  let Q : ℚ[X] :=
    C (-3*e^2)*X^6+
    C (3/2*(b*c-4*e*f))*X^5+
    C (-3/4*(a*b^2-c^2+8*e*l+4*f^2))*X^4+
    C ((24*a*b*c-b^3-48*e*j-48*f*l)/8)*X^3+
    C (-3/8*(4*a^2*b^2-4*a*c^2-5*b^2*c+16*f*j+8*l^2))*X^2+
    C (3/8*(4*a^2*b*c-3*a*b^3+8*b*c^2-16*j*l))*X+
    C (-(48*a^3*b^2-48*a^2*c^2+72*a*b^2*c+9*b^4-64*c^3+192*j^2-64*m)/64)
  have he : W^2-approxW a b c ^ 2=Q := by
    apply Polynomial.funext
    intro t
    simp only [Q,eval_sub,eval_pow,approx_eval,eval_add,eval_mul,eval_X,eval_C]
    have ht := h t
    unfold base short at ht
    unfold long
    linear_combination ht
  rw [he]
  unfold Q
  compute_degree!

private theorem constant_difference {W G : ℚ[X]}
    (hw : W.natDegree=6) (hg : G.natDegree=6) (hw₁ : W.leadingCoeff=1)
    (hg₁ : G.leadingCoeff=1) (hs : (W^2-G^2).natDegree≤6) :
    ∃ d : ℚ, W=G+C d := by
  have hc : (W+G).coeff 6≠0 := by
    have a := coeff_natDegree (p:=W)
    have b := coeff_natDegree (p:=G)
    rw [hw,hw₁] at a
    rw [hg,hg₁] at b
    rw [coeff_add,a,b]
    norm_num
  have hd := le_natDegree_of_ne_zero hc
  have hn : W+G ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hd; omega
  by_cases he : W-G=0
  · exact ⟨0,by rw [map_zero,add_zero,sub_eq_zero.mp he]⟩
  rw [sq_sub_sq, natDegree_mul hn he] at hs
  have hh : (W-G).natDegree=0 := by omega
  exact ⟨_,by linear_combination eq_C_of_natDegree_eq_zero hh⟩

theorem determine {a b c e f l j m : ℚ} {W : ℚ[X]} (hw : W.natDegree=6)
    (hw₁ : W.leadingCoeff=1)
    (h : ∀ t, (W.eval t)^2+3*short e f l j t^2=base a b c t^3+m) :
    ∃ d, ∀ t, long a b c d t ^ 2 + 3*short e f l j t ^ 2=base a b c t ^ 3+m := by
  have hg : (approxW a b c).natDegree=6 := by unfold approxW; compute_degree!
  have hg₁ : (approxW a b c).leadingCoeff=1 := by
    rw [←coeff_natDegree,hg]
    unfold approxW
    compute_degree!
  obtain ⟨d,hd⟩ := constant_difference hw hg hw₁ hg₁ (square_bound h)
  refine ⟨d,fun t => ?_⟩
  have hp : long a b c d t=W.eval t := by
    rw [hd,eval_add,eval_C,approx_eval]
    unfold long
    ring
  rw [hp,h]

#print axioms determine
end ThreeCubesResearch.QuarticTrace
