import CubicGapExceptionalRealHeight
import CubicGapExceptionalHeight

/-! A strict, arbitrarily strong comparison of actual cubic parameter values
from a simultaneous matrix-content condition on the exceptional Pell orbit. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalForwardHeight
open Topology Filter CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry CubicGapExceptionalHeight

theorem compare {A D G S H o p δ : ℝ} (ap : 0<A) (sp : 0<S) (hp : 0<H)
    (output : S^3*o≤D*G^3*H^3) (input : δ*H^3<p) (shift : A*D*G^3<δ*S^3) :
    A*o<p := by
  apply lt_of_mul_lt_mul_left (a:=S^3) _ (pow_nonneg sp.le 3)
  calc S^3*(A*o) = A*(S^3*o) := by ring
       _ ≤ A*(D*G^3*H^3) := mul_le_mul_of_nonneg_left output ap.le
       _ = (A*D*G^3)*H^3 := by ring
       _ < (δ*S^3)*H^3 := mul_lt_mul_of_pos_right shift (pow_pos hp 3)
       _ = S^3*(δ*H^3) := by ring
       _ < S^3*p := mul_lt_mul_of_pos_left input (pow_pos sp 3)

theorem contraction (a b c d k i j l m G A : ℤ) (gp : 0≤G) (ap : 0<A) (kn : k≠0)
    (s₀ t₀ : ℝ) (non : cubic (a:ℝ) b c d s₀ t₀≠0)
    (simple : ∀ x y : ℝ, (x≠0 ∨ y≠0) → cubic (a:ℝ) b c d x y=0 →
      dx (a:ℝ) b c x y≠0 ∨ dy (b:ℝ) c d x y≠0) :
    ∃ L : ℝ, 0<L ∧ ∀ᶠ w : ℝ×ℝ in 𝓝 (s₀,t₀), ∀ (s t r : ℤ) (ell : ℝ), ell≠0 →
      (s:ℝ)=ell*w.1 → (t:ℝ)=ell*w.2 → L<(height s t:ℝ) →
      ∀ᶠ h : ℝ in atTop, ∀ x y g u v : ℤ, (height x y:ℝ)=h →
      k*polar a b c d s t x y=r^2*level a b c d k s t →
      (height s t)^3≤G*|g| →
      linear₁ a b c d k s t x y=g*u → linear₂ a b c d k s t x y=g*v →
      A*|cubic a b c d (i*u+j*v) (l*u+m*v)| <
        min |cubic a b c d (x+r*s) (y+r*t)| |cubic a b c d (x-r*s) (y-r*t)| := by
  obtain ⟨D,dp,mat⟩ := cubic_contraction a b c d k i j l m
  obtain ⟨δ,ep,realwin⟩ := CubicGapExceptionalRealHeight.lower (a:ℝ) b c d s₀ t₀ non simple
  let L := max 1 ((A:ℝ)*D*G^3/δ)
  have one : 1≤L := le_max_left ..
  refine ⟨L,lt_of_lt_of_le zero_lt_one one,?_⟩
  filter_upwards [realwin] with w hw
  intro s t r ell en hs ht large
  have kr : (k:ℝ)≠0 := by exact_mod_cast kn
  have s1 : 1<(height s t:ℝ) := lt_of_le_of_lt one large
  have si : 0<height s t := by exact_mod_cast (zero_lt_one.trans s1)
  have sr : 0<(height s t:ℝ) := by exact_mod_cast si
  have sq : (height s t:ℝ)≤(height s t:ℝ)^3 := by nlinarith [sq_nonneg ((height s t:ℝ)-1)]
  have divlt : (A:ℝ)*D*G^3/δ<(height s t:ℝ) := lt_of_le_of_lt (le_max_right ..) large
  have scale : (A:ℝ)*D*G^3<δ*(height s t:ℝ)^3 := by
    have hh := (div_lt_iff₀ ep).mp divlt
    nlinarith [mul_le_mul_of_nonneg_left sq ep.le]
  filter_upwards [hw s t r k ell en kr hs ht,hw s t (-r) k ell en kr hs ht,eventually_gt_atTop (0:ℝ)] with h plus minus hp
  intro x y g u v he eqn cont mat₁ mat₂
  have hr : max |(x:ℝ)| |(y:ℝ)|=h := by simpa [height] using he
  have er : (k:ℝ)*polar (a:ℝ) b c d s t x y=(r:ℝ)^2*level (a:ℝ) b c d k s t := by
    dsimp [level,polar] at eqn ⊢; exact_mod_cast eqn
  have add := plus x y hr er
  have sub := minus x y hr (by simpa using er)
  have out := mat s t x y g u v G si gp cont mat₁ mat₂
  have outR : (height s t:ℝ)^3*|((cubic a b c d (i*u+j*v) (l*u+m*v):ℤ):ℝ)| ≤ (D:ℝ)*G^3*h^3 := by
    rw [←he]; exact_mod_cast out
  have cmp₁ := compare (A:=(A:ℝ)) (by exact_mod_cast ap) sr hp outR add scale
  have cmp₂ := compare (A:=(A:ℝ)) (by exact_mod_cast ap) sr hp outR sub scale
  apply lt_min
  · dsimp [cubic] at cmp₁ ⊢; exact_mod_cast cmp₁
  · simp only [neg_mul,←sub_eq_add_neg] at cmp₂
    dsimp [cubic] at cmp₂ ⊢; exact_mod_cast cmp₂

#print axioms contraction
end ThreeCubesResearch.CubicGapExceptionalForwardHeight
