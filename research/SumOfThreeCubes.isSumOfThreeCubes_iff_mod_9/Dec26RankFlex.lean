import Dec26RankCenter
import PolynomialSectionNorm

/-! A rational cubic parametrization with a boundary flex at infinity.
After translating its parameter the cubic half-difference has no square
term. A pair of numerator coordinates has the constant nonzero sum s. -/
namespace ThreeCubesResearch.RankLine

def Flex (n : ℚ) : Prop :=
  ∃ s w u v a c p r b q : ℚ, s ≠ 0 ∧ w ≠ 0 ∧
    ∀ t : ℚ, s^3 + 3*s*(w*(t^3+u*t+v))^2 + 4*(p*t^2+q*t+r)^3 =
      4*n*(a*t^2+b*t+c)^3

theorem flex_center {n s w u v a c p r b q : ℚ}
    (hn : ∀ x : ℚ, x^3 ≠ n) (hs : s ≠ 0) (hw : w ≠ 0)
    (h : ∀ t : ℚ, s^3 + 3*s*(w*(t^3+u*t+v))^2 + 4*(p*t^2+q*t+r)^3 =
      4*n*(a*t^2+b*t+c)^3) :
    b=0 ∧ q=0 ∧ v=0 ∧ c≠0 ∧ 2*(s/(2*c))^3+(r/c)^3=n := by
  have he : Eqn (4*n) 4 (3*s*w^2) (s^3) a b c p q r u v := by
    intro t
    linear_combination -h t
  have hsep : Separate (4*n) 4 := by
    intro x hx
    exact hn x (by linear_combination hx/4)
  have hk : 0 < 3*s*w^2*s^3 := by
    rw [show 3*s*w^2*s^3=3*s^4*w^2 by ring]
    positivity
  obtain ⟨hb,hq,hv,hc⟩ := centered hsep (by norm_num) hk he
  have h0 : c ≠ 0 := by
    intro h0
    subst c
    apply PolynomialSectionNorm.cube_ne_two (-2*r/s)
    field_simp
    linarith only [hc]
  refine ⟨hb,hq,hv,h0,?_⟩
  field_simp
  linear_combination -hc

set_option maxHeartbeats 900000 in
theorem repeated_gives_flex {n x y : ℚ} (hn : ∀ z : ℚ, z^3 ≠ n)
    (he : 2*x^3+y^3=n) : Flex n := by
  have hx : x ≠ 0 := fun hh => hn y (by simpa [hh] using he)
  have hxy : x^3+y^3 ≠ 0 := fun hh => hn x (by linear_combination he-hh)
  have h0 : n ≠ 0 := fun hh => hn 0 (by simp [hh])
  refine ⟨-4*x*(x^3+y^3)*n, 6*x^7, (2*x^3*y+y^4)/x^4, 0,
    3*x^4*y^2, n*(y^3-2*x^3), 3*x^4*n, y*n*(y^3+4*x^3), 0, 0,
    by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hxy) h0,
    by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx), ?_⟩
  intro t
  subst n
  field_simp
  ring

theorem flex_iff {n : ℚ} (hn : ∀ z : ℚ, z^3 ≠ n) :
    Flex n ↔ ∃ x y : ℚ, 2*x^3+y^3=n := by
  constructor
  · rintro ⟨s,w,u,v,a,c,p,r,b,q,hs,hw,h⟩
    exact ⟨_,_,(flex_center hn hs hw h).2.2.2.2⟩
  · rintro ⟨x,y,he⟩
    exact repeated_gives_flex hn he

end ThreeCubesResearch.RankLine
