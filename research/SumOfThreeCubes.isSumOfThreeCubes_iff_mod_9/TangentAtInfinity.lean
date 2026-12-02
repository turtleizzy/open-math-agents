import TangentPencil
import Mathlib.NumberTheory.FLT.Three

/-! The points at infinity of an integral tangent family. Fermat's theorem
for exponent three rules out any rational point at infinity on the tangent
plane when the squared numerators of its center are pairwise distinct. -/

namespace ThreeCubesResearch.TangentAtInfinity

open CubicPath TangentPencil

def offset (P W : Point ℤ) (i : Fin 4) := P 3*W i-P i*W 3

def minor (P U V : Point ℤ) := U 1*offset P V 2-U 2*offset P V 1

private theorem two_zeros {u v a b : ℤ} (hab : a≠b)
    (h : u^3+v^3=0) (ht : a*u+b*v=0) : u=0 ∧ v=0 := by
  have huv : u = -v := (show Odd 3 by decide).pow_injective (by linear_combination h)
  have hv : v=0 := (mul_eq_zero.mp (show (b-a)*v=0 by rw [huv] at ht; linear_combination ht)).resolve_left
    (sub_ne_zero.mpr (Ne.symm hab))
  exact ⟨by simp [huv,hv],hv⟩

theorem zero_at_infinity {a b c u v w : ℤ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h : u^3+v^3+w^3=0) (ht : a*u+b*v+c*w=0) : u=0 ∧ v=0 ∧ w=0 := by
  by_cases hu : u=0
  · obtain ⟨hv,hw⟩ := two_zeros hbc (by simpa [hu] using h) (by simpa [hu] using ht)
    exact ⟨hu,hv,hw⟩
  by_cases hv : v=0
  · obtain ⟨hz,_⟩ := two_zeros hac (by simpa [hv] using h) (by simpa [hv] using ht)
    exact (hu hz).elim
  by_cases hw : w=0
  · obtain ⟨hz,_⟩ := two_zeros hab (by simpa [hw] using h) (by simpa [hw] using ht)
    exact (hu hz).elim
  exact ((fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) u v (-w) hu hv
    (neg_ne_zero.mpr hw) (by linear_combination h)).elim

theorem tangent_zero {n : ℤ} {P W : Point ℤ} (hp : On n P) (hw : mix n P W=0)
    (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2)
    (he : third n P W 3=0) : offset P W 0=0 ∧ offset P W 1=0 ∧ offset P W 2=0 := by
  unfold On at hp
  unfold third surface mix at he
  unfold mix at hw
  apply zero_at_infinity h01 h02 h12
  · unfold offset
    linear_combination (P 3)^2*he+3*(P 3)*(W 3)^2*hw-(W 3)^3*hp
  · unfold offset
    linear_combination P 3*hw-W 3*hp

/-- An independent second direction precludes every zero of the binary
denominator with a nonzero second parameter. -/
theorem pencil_nonzero {n : ℤ} {P U V : Point ℤ} (hp : On n P)
    (hu : mix n P U=0) (hv : mix n P V=0) (hu3 : U 3=0)
    (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2)
    (hfree : minor P U V≠0) (x y : ℤ) (hy : y≠0) : third n P (lin x y U V) 3≠0 := by
  intro e
  have hw : mix n P (lin x y U V)=0 := by rw [mix_lin,hu,hv]; ring
  obtain ⟨_,h1,h2⟩ := tangent_zero hp hw h01 h02 h12 e
  apply mul_ne_zero hy hfree
  simp only [offset,lin,hu3] at h1 h2
  unfold minor offset
  linear_combination U 1*h2-U 2*h1

theorem independent_lift {n m : ℤ} {P U V : Point ℤ} (hm : m≠0)
    (hp0 : P 0≠0) (hD : P 3≠0) (hU : mix n P U=0) (hu3 : U 3=0)
    (hF : surface n U≠0) (hv : mix n P V=0) (hc : IsCoprime m (third n P V 3)) :
    ∃ W : Point ℤ, mix n P W=0 ∧ IsCoprime m (third n P W 3) ∧ minor P U W≠0 := by
  by_cases hmV : minor P U V=0
  · have oneOf : U 1≠0 ∨ U 2≠0 := by
      by_contra! e
      have ht := hU
      simp [mix,e.1,e.2,hu3] at ht
      have h0 := ht.resolve_left hp0
      exact hF (by simp [surface,hu3,e.1,e.2,h0])
    obtain ⟨T,hT,det⟩ : ∃ T : Point ℤ, mix n P T=0 ∧ minor P U T≠0 := by
      rcases oneOf with h | h
      · refine ⟨![P 2^2,0,-P 0^2,0],?_,?_⟩
        · simp [mix]; ring
        · simp [minor,offset,h,hD,hp0]
      · refine ⟨![P 1^2,-P 0^2,0,0],?_,?_⟩
        · simp [mix]; ring
        · simp [minor,offset,h,hD,hp0]
    let W := lin 1 m V T
    have hdiv : m ∣ third n P W 3-third n P V 3 := by
      have div (A B C D : Point ℤ) : m ∣ atBinary A B C D 1 m 3 - A 3 :=
        ⟨B 3+C 3*m+D 3*m^2,by unfold atBinary; ring⟩
      dsimp only [W]; rw [expand]
      exact div _ _ _ _
    obtain ⟨z,hz⟩ := hdiv
    obtain ⟨u,v,eqn⟩ := hc
    refine ⟨W,by dsimp only [W]; rw [mix_lin,hv,hT]; ring,⟨u-v*z,v,by linear_combination eqn+v*hz⟩,?_⟩
    have h : minor P U W=minor P U V+m*minor P U T := by simp [W,minor,lin,offset]; ring
    rw [h,hmV,zero_add]; exact mul_ne_zero hm det
  · exact ⟨V,hv,hc,hmV⟩

end ThreeCubesResearch.TangentAtInfinity
