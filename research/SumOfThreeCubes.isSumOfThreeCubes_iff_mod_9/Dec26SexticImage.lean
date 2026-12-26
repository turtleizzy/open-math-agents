import Dec26SexticChord

/-! The exact image of the two-cube conditions, away from an exceptional
pair sum for which the level already has a direct solution. -/

namespace ThreeCubesResearch.SexticCubic

variable {n s z r : ℚ}

theorem mix_expand (b c u v w t X Y : ℚ) :
    mix b c u v (u*X+w*Y) (v*X+t*Y) =
      3*dep b c u v*X+mix b c u v w t*Y ∧
    mix b c (u*X+w*Y) (v*X+t*Y) u v =
      3*dep b c u v*X^2+2*mix b c u v w t*X*Y+mix b c w t u v*Y^2 := by
  unfold mix dep
  constructor <;> ring

theorem frame (hn : n≠0) (hs : s≠0) (hne : 2*s^3+9*n≠0)
    (he : 4*z^3-3*s*r^2=s^3+4*n) (ha : Aux n s z r) :
    ∃ A B p q D y : ℚ, D≠0 ∧ (y=1 ∨ y= -1) ∧
      L n A B=1/s*D^2 ∧ M n A B=y*D^3 ∧ F n A B p q=D^3 ∧
      H n A B p q= -3*(-z/s)*D^4 ∧ G n A B p q= -27*(r/(3*s))*D^6 := by
  obtain ⟨u,v,h⟩ := ha
  let b := -z/s
  let c := r/(3*s)
  have hi : dep b c u v= -n := by
    unfold dep b c
    field_simp
    linear_combination h
  obtain ⟨w,t,U,V,det,m₀,m₁,hc,hD⟩ := depress hi hn
  have hd : 4*n*U^3-27*n^2*V^2=1+4*n*(1/s)^3 := by
    rw [hD]
    unfold b c
    field_simp
    linear_combination 9*he
  have hne' : 2+9*n*(1/s)^3≠0 := by
    intro bad
    apply hne
    field_simp at bad
    linear_combination bad
  obtain ⟨X,Y,y,hy,hy',hj,hl,hm⟩ := chord hn (one_div_ne_zero hs) hd hne'
  let A := -3*n*X^2+U*Y^2-6*n
  let B := -3*n*X-6*n
  have hj' := expand_dep b c u v w t X Y
  obtain ⟨hi₁,hj₁⟩ := mix_expand b c u v w t X Y
  rw [hi,m₀,m₁,hc] at hj'
  rw [hi,m₀] at hi₁
  rw [hi,m₀,m₁] at hj₁
  have hj₂ : dep b c (u*X+w*Y) (v*X+t*Y)= -n := by
    unfold val₀ at hj'
    linear_combination hj'+hj
  have hb : mix b c u v (u*X+w*Y) (v*X+t*Y)=B+6*n := by
    unfold B
    linear_combination hi₁
  have ha' : mix b c (u*X+w*Y) (v*X+t*Y) u v=A+6*n := by
    unfold A
    linear_combination hj₁
  have pb := pull_back hi hj₂ hb ha'
  rw [show u*(v*X+t*Y)-v*(u*X+w*Y)=Y by linear_combination Y*det] at pb
  exact ⟨A,B,_,_,Y,y,hy,hy',hl,hm,pb⟩

theorem chart_swap (h : Chart n s z r) : Chart n s z (-r) := by
  obtain ⟨A,B,d,p,q,u,hs,hd,hu,hl,hm,hf,hh,hj⟩ := h
  refine ⟨B,A,d,q,p,u,hs,hd,hu,?_,?_,?_,?_,?_⟩
  · unfold L at *
    linear_combination hl
  · unfold M at *
    linear_combination hm
  · unfold F at *
    linear_combination hf
  · unfold SexticCubic.h H₁ K₁ at hh ⊢
    linear_combination hh
  · unfold j C E at hj ⊢
    linear_combination -hj

theorem chart_iff (hn : n≠0) (hs : s≠0) (hne : 2*s^3+9*n≠0) :
    Chart n s z r ↔ 4*z^3-3*s*r^2=s^3+4*n ∧ Aux n s z r := by
  refine ⟨fun h => ⟨chart_level h,chart_aux h⟩,?_⟩
  rintro ⟨he,ha⟩
  obtain ⟨A,B,p,q,D,y,hD,hy,hl,hm,hf,hH,hG⟩ := frame hn hs hne he ha
  have hsign : Chart n s z (-y*r) := by
    have ny : y≠0 := by rcases hy with rfl | rfl <;> norm_num
    let d := y*D/s
    have hd : d≠0 := div_ne_zero (mul_ne_zero ny hD) hs
    have hL : L n A B=s*d^2 := by
      rw [hl]
      unfold d
      rcases hy with rfl | rfl <;> field_simp
    have hM : M n A B=(s*d)^3 := by
      rw [hm]
      unfold d
      rcases hy with rfl | rfl <;> field_simp
    obtain ⟨h₁,h₂,_⟩ := normalized hL hM p q
    refine ⟨A,B,d,p,q,D,hs,hd,hD,hL,hM,hf,?_,?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero hs (pow_ne_zero 2 hd))
      rw [← h₁,hH]
      unfold d
      rcases hy with rfl | rfl <;> field_simp
    · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 3 hd))
      rw [← h₂,hG]
      unfold d
      rcases hy with rfl | rfl <;> field_simp <;> ring
  rcases hy with rfl | rfl
  · simpa using chart_swap hsign
  · simpa using hsign

#print axioms frame
#print axioms chart_iff

end ThreeCubesResearch.SexticCubic
