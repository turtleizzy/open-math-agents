import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic

namespace ThreeCubesResearch.FixedQuadraticTangent

theorem cube_quotient {R : Type*} [CommRing R] [IsDomain R] {p : R}
    (hp : Prime p) {e : ℕ} (he : emultiplicity p (3:R)=e) (hne : ¬3∣e)
    {s v : R} (eq : s^3=3*v) : p∣v := by
  by_contra h
  have hv := congrArg (emultiplicity p) eq
  rw [emultiplicity_pow hp, emultiplicity_mul hp,he,emultiplicity_eq_zero.mpr h,add_zero] at hv
  by_cases hf : FiniteMultiplicity p s
  · rw [hf.emultiplicity_eq_multiplicity] at hv
    have hnat : 3*multiplicity p s=e := by exact_mod_cast hv
    exact hne ⟨_,hnat.symm⟩
  · rw [emultiplicity_eq_top.mpr hf] at hv
    simp at hv

theorem product_reduction {R F : Type*} [CommRing R] [IsDomain R] [CommRing F] [IsDomain F] [CharP F 3]
    (res : R →+* F) {p : R} (hp : Prime p) (ker : ∀ x, res x=0 ↔ p∣x)
    {e : ℕ} (he : emultiplicity p (3:R)=e) (hne : ¬3∣e)
    (a b c k : R) (eq : a^3+b^3+c^3=3*k) :
    res a+res b+res c=0 ∧ res a*res b*res c=res k := by
  let s := a+b+c
  let q := a*b+b*c+c*a
  have hi : s^3=3*(k+s*q-a*b*c) := by dsimp [s,q];linear_combination eq
  have hs3 := congrArg res hi
  have h3 : (3:F)=0 := by exact CharP.cast_eq_zero F 3
  have hres : res (3:R)=0 := (map_natCast res 3).trans h3
  simp [hres] at hs3
  have hs : res a+res b+res c=0 := by simpa [s] using hs3
  have hh := (ker _).mpr (cube_quotient hp he hne hi)
  simp [s,hs] at hh
  exact ⟨hs,by linear_combination -hh⟩

theorem reduced_tangent {F : Type*} [Field F] {a b c x y z : F}
    (s : a+b+c=0) (p : a*b*c=0) (prim : a≠0 ∨ b≠0 ∨ c≠0)
    (t : x+y+z=0) (plane : a^2*x+b^2*y+c^2*z=0) : x*y*z=0 := by
  have one (a b x y z : F) (ha : a≠0) (hab : a+b=0)
      (hxy : x+y+z=0) (hsq : a^2*x+b^2*y=0) : z=0 := by
    have hb : b= -a := by linear_combination hab
    have hp : a^2*(x+y)=0 := by rw [hb] at hsq;linear_combination hsq
    have hxy0 := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ ha)
    linear_combination hxy-hxy0
  rcases mul_eq_zero.mp p with hp | hc
  · rcases mul_eq_zero.mp hp with ha | hb
    · subst a
      simp at s plane prim
      have hb : b≠0 := by intro hb; simp [hb] at s; simp [hb,s] at prim
      have hx := one b c y z x hb s (by linear_combination t) plane
      simp [hx]
    · subst b
      simp at s plane prim
      have ha : a≠0 := by intro ha; simp [ha] at s; simp [ha,s] at prim
      have hy := one a c x z y ha s (by linear_combination t) plane
      simp [hy]
  · subst c
    simp at s plane prim
    have ha : a≠0 := by intro ha; simp [ha] at s; simp [ha,s] at prim
    have hz := one a b x y z ha s t plane
    simp [hz]

theorem no_tangent {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 3]
    (res : R →+* F) {p : R} (hp : Prime p) (ker : ∀ x, res x=0 ↔ p∣x)
    {e : ℕ} (he : emultiplicity p (3:R)=e) (hne : ¬3∣e)
    {a b c x y z k : R} (bd : a^3+b^3+c^3=0)
    (prim : res a≠0 ∨ res b≠0 ∨ res c≠0) (hk : res k≠0)
    (target : x^3+y^3+z^3=3*k) : a^2*x+b^2*y+c^2*z≠0 := by
  intro h
  obtain ⟨s,p0⟩ := product_reduction res hp ker he hne a b c 0 (by simpa using bd)
  obtain ⟨t,p1⟩ := product_reduction res hp ker he hne x y z k target
  have hplane := congrArg res h
  simp only [map_add,map_mul,map_pow,map_zero] at hplane
  have hh := reduced_tangent s (by simpa using p0) prim t hplane
  exact hk (p1.symm.trans hh)

open Polynomial

theorem no_linear_residue {F : Type*} [Field F] {a b c g : Polynomial F}
    (hs : a+b+c=0) (hg : g.natDegree=1) : a*b*c ≠ g := by
  intro he
  have gne : g≠0 := by intro hz;simp [hz] at hg
  have abc : a*b*c≠0 := he ▸ gne
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp abc
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  have hdeg : a.natDegree+b.natDegree+c.natDegree=1 := by
    rw [← natDegree_mul ha hb, ← natDegree_mul hab hc,he,hg]
  have one (u v w : Polynomial F) (s : u+v+w=0) :
      u.natDegree≤max v.natDegree w.natDegree := by
    have hi : u = -(v+w) := by linear_combination s
    rw [hi,natDegree_neg]
    exact natDegree_add_le _ _
  have hd1 := one a b c hs
  have hd2 := one b a c (by linear_combination hs)
  have hd3 := one c a b (by linear_combination hs)
  omega

theorem constant_residue {F : Type*} [Field F] {a b c g : Polynomial F}
    (hg : g≠0) (hd : g.natDegree=0) (hp : a*b*c=g) :
    a.natDegree=0 ∧ b.natDegree=0 ∧ c.natDegree=0 := by
  have abc : a*b*c≠0 := hp ▸ hg
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp abc
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  have hdeg : a.natDegree+b.natDegree+c.natDegree=0 := by
    rw [← natDegree_mul ha hb, ← natDegree_mul hab hc,hp,hd]
  omega

theorem reflection_denominator {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 3]
    (res : R →+* F) {p : R} (hp : Prime p) (ker : ∀ x, res x=0 ↔ p∣x)
    {e : ℕ} (he : emultiplicity p (3:R)=e) (hne : ¬3∣e)
    {a b c x y z k : R} (bd : a^3+b^3+c^3=0)
    (prim : res a≠0 ∨ res b≠0 ∨ res c≠0) (hk : res k≠0)
    (target : x^3+y^3+z^3=3*k) : res (a^2*x+b^2*y+c^2*z)≠0 := by
  intro h
  obtain ⟨s,p0⟩ := product_reduction res hp ker he hne a b c 0 (by simpa using bd)
  obtain ⟨t,p1⟩ := product_reduction res hp ker he hne x y z k target
  simp only [map_add,map_mul,map_pow] at h
  have hh := reduced_tangent s (by simpa using p0) prim t h
  exact hk (p1.symm.trans hh)

theorem reflection_swap {F : Type*} [Field F] {a x y z h : F} (ha : a≠0)
    (hz : z≠0) (hs : x+y+z=0)
    (polar : h*(a^2*x+(-a)^2*y)=a*x^2+(-a)*y^2) :
    x-h*a=y ∧ y-h*(-a)=x := by
  have hxy : x+y≠0 := by intro h; exact hz (by linear_combination hs-h)
  have hp : (a*(x+y))*(h*a-(x-y))=0 := by linear_combination polar
  have hh := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero ha hxy)
  exact ⟨by linear_combination -hh,by linear_combination hh⟩

theorem reflection_inverse {R : Type*} [CommRing R] {a b c x y z h : R}
    (bd : a^3+b^3+c^3=0)
    (polar : h*(a^2*x+b^2*y+c^2*z)=a*x^2+b*y^2+c*z^2) :
    a^2*(x-h*a)+b^2*(y-h*b)+c^2*(z-h*c)=a^2*x+b^2*y+c^2*z ∧
    a*(x-h*a)^2+b*(y-h*b)^2+c*(z-h*c)^2= -(a*x^2+b*y^2+c*z^2) ∧
    (x-h*a)^3+(y-h*b)^3+(z-h*c)^3=x^3+y^3+z^3 := by
  exact ⟨by linear_combination -h*bd,by linear_combination h^2*bd-2*polar,
    by linear_combination -h^3*bd + 3*h*polar⟩

end ThreeCubesResearch.FixedQuadraticTangent
#print axioms ThreeCubesResearch.FixedQuadraticTangent.cube_quotient
#print axioms ThreeCubesResearch.FixedQuadraticTangent.product_reduction
#print axioms ThreeCubesResearch.FixedQuadraticTangent.reduced_tangent
#print axioms ThreeCubesResearch.FixedQuadraticTangent.no_tangent

#print axioms ThreeCubesResearch.FixedQuadraticTangent.no_linear_residue
#print axioms ThreeCubesResearch.FixedQuadraticTangent.constant_residue

#print axioms ThreeCubesResearch.FixedQuadraticTangent.reflection_denominator
#print axioms ThreeCubesResearch.FixedQuadraticTangent.reflection_swap
#print axioms ThreeCubesResearch.FixedQuadraticTangent.reflection_inverse
