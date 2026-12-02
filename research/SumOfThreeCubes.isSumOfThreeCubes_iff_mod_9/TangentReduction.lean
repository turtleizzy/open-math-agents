import BinaryTangent

/-! Over a field of characteristic distinct from two and three, the raw
tangent parametrization produces an affine point from every affine center.
For a center at infinity the same test succeeds precisely when its three
numerators are nonzero. -/

namespace ThreeCubesResearch.TangentReduction

variable {K : Type*} [Field K]

private theorem affine_direction (h2 : (2:K)≠0) (h3 : (3:K)≠0) (a b c : K) :
    ∃ x y z : K, a^2*x+b^2*y+c^2*z=0 ∧ x^3+y^3+z^3≠0 := by
  by_cases ha : a=0
  · exact ⟨1,0,0,by simp [ha],by simp⟩
  by_contra! h
  have hb6 := h (b^2) (-a^2) 0 (by ring)
  have hc6 := h (c^2) 0 (-a^2) (by ring)
  have hb : b≠0 := by
    rintro rfl; simp [ha] at hb6
  have hc : c≠0 := by
    rintro rfl; simp [ha] at hc6
  have hs := h (b^2+c^2) (-a^2) (-a^2) (by ring)
  have ht := h (b^2-c^2) (-a^2) (a^2) (by ring)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero 2 hb)) (pow_ne_zero 4 hc)
  linear_combination hs+ht-2*hb6

def good (n a b c d : K) : Prop :=
  ∃ x y z w : K, a^2*x+b^2*y+c^2*z=n*d^2*w ∧
    (x^3+y^3+z^3-n*w^3)*d-3*(a*x^2+b*y^2+c*z^2-n*d*w^2)*w≠0

private theorem pair {a b x y : K} (hc : a^3+b^3=0) (ht : a^2*x+b^2*y=0) :
    a*x^2+b*y^2=0 := by
  by_cases ha : a=0
  · subst a; simp at hc; simp [hc]
  apply (mul_eq_zero.mp (show a^3*(a*x^2+b*y^2)=0 by
    linear_combination (a^2*x-b^2*y)*ht+b*y^2*hc)).resolve_left (pow_ne_zero 3 ha)

/-- Exact criterion for a nonzero denominator in the homogeneous tangent
parametrization. It applies in particular to reduction modulo every prime
at least five. -/
theorem good_iff (h2 : (2:K)≠0) (h3 : (3:K)≠0) {n a b c d : K}
    (h : a^3+b^3+c^3=n*d^3) :
    good n a b c d ↔ d≠0 ∨ (a≠0 ∧ b≠0 ∧ c≠0) := by
  by_cases hd : d=0
  · subst d
    simp only [zero_pow (by decide : 3≠0),mul_zero] at h
    simp only [ne_eq,not_true_eq_false,false_or]
    constructor
    · rintro ⟨x,y,z,w,ht,hg⟩
      simp at ht hg
      have hn : a*x^2+b*y^2+c*z^2≠0 := by
        intro hz; simp [hz] at hg
      refine ⟨?_,?_,?_⟩
      · rintro rfl
        simp at h ht hn
        exact hn (pair h ht)
      · rintro rfl
        simp at h ht hn
        exact hn (pair h ht)
      · rintro rfl
        simp at h ht hn
        exact hn (pair h ht)
    · rintro ⟨ha,hb,hc⟩
      refine ⟨b^2,-a^2,0,1,by ring,?_⟩
      have he : a*(b^2)^2+b*(-a^2)^2= -(a*b*c^3) := by linear_combination a*b*h
      simp only [even_two.neg_pow] at he
      simp [he,h3,ha,hb,hc]
  · simp only [hd,ne_eq,not_false_eq_true,true_or,iff_true]
    obtain ⟨x,y,z,ht,hf⟩ := affine_direction h2 h3 a b c
    exact ⟨x,y,z,0,by simpa using ht,by simpa using mul_ne_zero hf hd⟩

end ThreeCubesResearch.TangentReduction
