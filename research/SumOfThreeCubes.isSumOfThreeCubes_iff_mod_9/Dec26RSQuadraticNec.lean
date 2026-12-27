import Dec26RSGenusFour

/-! Combining the two arithmetic descent conditions for a quadratic coordinate.
The function-field descents themselves are proved on paper. -/
namespace ThreeCubesResearch.RaySufficiency.QuadraticNec

def P (n u : ℚ) := n-u^3
def F (n u : ℚ) := u^6-20*n*u^3-8*n^2

theorem norm_square (n u : ℚ) :
    F n u^2=(u^4+8*n*u)^3+64*P n u^3*n := by
  unfold F P
  ring

theorem double_cube {n u c v : ℚ} (hv : n-c^3=2*v^3)
    (hu : 4*P n u*c= -(u^4+8*n*u)) :
    F n u^2=2*(4*P n u*v)^3 := by
  have he : u^4+8*n*u= -(4*P n u*c) := by linear_combination hu
  rw [norm_square,he]
  linear_combination 64*(P n u)^3*hv

theorem classes {f p g t : ℚ} (hg : g≠0) (hp : p≠0)
    (hf : f^2=2*g^3) (ht : p*f=t^3) :
    ∃ W w : ℚ, w≠0 ∧ f=4*W^3 ∧ p=2*w^3 := by
  let W := f/(2*g)
  have hW : f=4*W^3 := by
    dsimp [W]
    field_simp
    linear_combination -4*f*hf
  have hf0 : f≠0 := by
    intro e
    have he : 2*g^3≠0 := by exact mul_ne_zero (by decide) (pow_ne_zero 3 hg)
    apply he
    rw [←hf,e]
    rfl
  have hW0 : W≠0 := by intro e;rw [hW,e] at hf0;norm_num at hf0
  let w := t/(2*W)
  have hw : p=2*w^3 := by
    dsimp [w]
    field_simp
    rw [hW] at ht
    linear_combination ht
  exact ⟨W,w,by intro e;rw [hw,e] at hp;norm_num at hp,hW,hw⟩

theorem vanishing {n u W w : ℚ} (hw : w≠0)
    (hf : F n u=4*W^3) (hp : P n u=2*w^3) : u=0 := by
  have hn : n=u^3+2*w^3 := by unfold P at hp;linear_combination hp
  unfold F at hf
  rw [hn] at hf
  have he : (-W/(2*w^2))^3=1+18*(u/(2*w))^3+54*(u/(2*w))^6 := by
    field_simp
    linear_combination 2*hf
  exact (div_eq_zero_iff.mp (GenusFour.rational he)).resolve_right (by
    exact mul_ne_zero (by decide) hw)

theorem necessary {n A c u v ε k t : ℚ} (hn : ∀ x : ℚ, n≠x^3)
    (hk : k≠0) (he : ε=1 ∨ ε= -3) (hv : n-c^3=2*v^3)
    (hu : 4*P n u*c= -(u^4+8*n*u)) (ht : P n u*F n u=t^3)
    (ha : A=1/(4*ε*k^2*P n u)) :
    c=0 ∧ (∃ w : ℚ, n=2*w^3) ∧
    ∃ s : ℚ, s≠0 ∧ (n/A^3=16*s^6 ∨ n/A^3= -432*s^6) := by
  have hp : P n u≠0 := sub_ne_zero.mpr (hn u)
  have hv0 : v≠0 := by
    intro e
    rw [e] at hv
    exact hn c (by linarith)
  have hg : 4*P n u*v≠0 := mul_ne_zero (mul_ne_zero (by decide) hp) hv0
  obtain ⟨W,w,hw,hf,hp'⟩ := classes hg hp (double_cube hv hu) ht
  have h0 := vanishing hw hf hp'
  subst u
  have hc : c=0 := by
    apply (mul_eq_zero.mp (show 4*P n 0*c=0 by linear_combination hu)).resolve_left
    exact mul_ne_zero (by decide) hp
  have hn' : n=2*w^3 := by simpa [P] using hp'
  have hs : 2*k*w^2≠0 := mul_ne_zero (mul_ne_zero (by decide) hk) (pow_ne_zero 2 hw)
  refine ⟨hc,⟨w,hn'⟩,2*k*w^2,hs,?_⟩
  rw [ha,hp',hn',one_div,inv_pow,div_inv_eq_mul]
  rcases he with h|h
  · left;rw [h];ring
  · right;rw [h];ring

#print axioms necessary
end ThreeCubesResearch.RaySufficiency.QuadraticNec
