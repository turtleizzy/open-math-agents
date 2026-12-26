import Dec26FlexClass

/-! Varying q, the trivial nonzero cube class is available without
an assumption on the rank of a Mordell curve. -/
namespace ThreeCubesResearch.Flex

theorem no_three (r : ℚ) : r^2≠3 := by
  intro he
  have hs : IsSquare ((3:ℕ):ℚ) := ⟨r,by simpa [sq] using he.symm⟩
  obtain ⟨a,ha⟩ := Rat.isSquare_natCast_iff.mp hs
  by_cases h : a≤1
  · nlinarith
  · have : 2≤a := by omega
    nlinarith

def den (m : ℚ) := m^2+3*m+3
def xx (m : ℚ) := (m^2-3)/den m
def yy (m : ℚ) := (-2*m^2-6*m-3)/den m

theorem tangent_ratios (m : ℚ) :
    yy m^3=xx m^3+3*m*(xx m-1) ∧ xx m≠0 ∧ yy m≠0 ∧
    (m+2≠0 → xx m≠1) := by
  have hp : den m≠0 := by unfold den; nlinarith [sq_nonneg (2*m+3)]
  unfold xx yy
  refine ⟨?_,div_ne_zero (sub_ne_zero.mpr (no_three m)) hp,div_ne_zero ?_ hp,?_⟩
  · field_simp
    unfold den
    ring
  · intro h
    apply no_three (2*m+3)
    linear_combination -2*h
  · intro hn h
    apply hn
    rw [div_eq_iff hp] at h
    unfold den at h
    linear_combination -h/3

theorem cube_branch {h g : ℚ} (hh : h≠0) (hg : g≠0)
    (he : 3*h^3+2*g^2≠0) :
    ∃ q t : ℚ, q≠0 ∧ t≠0 ∧ skew h g q≠0 ∧ rad h g q=t^3 := by
  let u := -g/h
  have hu : u≠0 := div_ne_zero (neg_ne_zero.mpr hg) hh
  have gu : g= -h*u := by unfold u; field_simp
  let m := 3*h/u^2
  have hm : m*u^2=3*h := div_mul_cancel₀ _ (pow_ne_zero _ hu)
  have h2 : m+2≠0 := by
    intro eq
    apply he
    rw [gu]
    linear_combination h^2*u^2*eq-h^2*hm
  obtain ⟨hy,hx,ht,hp⟩ := tangent_ratios m
  refine ⟨u*xx m/2,u*yy m,div_ne_zero (mul_ne_zero hu hx) (by decide),
    mul_ne_zero hu ht,?_,?_⟩
  · unfold skew
    intro eq
    apply hp h2
    apply mul_left_cancel₀ (mul_ne_zero hh hu)
    linear_combination eq-gu
  · unfold rad skew
    linear_combination -u^3*hy - 3*u*(xx m-1)*hm + 9*gu

theorem class_one {h g : ℚ} (hh : h≠0) (hg : g≠0) (he : 3*h^3+2*g^2≠0) :
    HasClass 1 h g := by
  obtain ⟨q,t,_,nt,ns,eq⟩ := cube_branch hh hg he
  refine ⟨q,skew h g q*t,mul_ne_zero ns nt,?_⟩
  rw [(line_data _ _ _).2.1,eq,one_mul,mul_pow]

#print axioms tangent_ratios
#print axioms cube_branch
#print axioms class_one

end ThreeCubesResearch.Flex
