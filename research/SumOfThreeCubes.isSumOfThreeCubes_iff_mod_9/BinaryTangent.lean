import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! A tangent-plane construction with binary cubic denominators. The example
at 114 uses the rational point [-77:-17:148:29]. Its denominator form is
irreducible over the rationals and has no fixed prime divisor. -/

namespace ThreeCubesResearch.BinaryTangent

open SumOfThreeCubes Polynomial

def cubic {R : Type*} [CommRing R] (a b c d u v : R) :=
  a*u^3+b*u^2*v+c*u*v^2+d*v^3

/-- Third intersection of the tangent line spanned by P and W, where P is
on the projective cubic and W is in its tangent plane. -/
theorem tangent {R : Type*} [CommRing R] {n a b c d x y z w : R}
    (hP : a^3+b^3+c^3=n*d^3) (hW : a^2*x+b^2*y+c^2*z=n*d^2*w) :
    let f := x^3+y^3+z^3-n*w^3
    let g := 3*(a*x^2+b*y^2+c*z^2-n*d*w^2)
    (f*a-g*x)^3+(f*b-g*y)^3+(f*c-g*z)^3=n*(f*d-g*w)^3 := by
  intro f g
  have hz : f^3*(a^3+b^3+c^3-n*d^3)-3*f^2*g*(a^2*x+b^2*y+c^2*z-n*d^2*w)=0 := by
    rw [hP,hW]; ring
  calc
    _ = n*(f*d-g*w)^3 +
        (f^3*(a^3+b^3+c^3-n*d^3)-3*f^2*g*(a^2*x+b^2*y+c^2*z-n*d^2*w)) +
        f*g^2*(3*(a*x^2+b*y^2+c*z^2-n*d*w^2))-g^3*(x^3+y^3+z^3-n*w^3) := by ring
    _ = _ := by change _ + _ + f*g^2*g-g^3*f = _; rw [hz]; ring

def denominator {R : Type*} [CommRing R] (u v : R) :=
  cubic 143425 (-586122) 456452 (-238800) u v

/-- Exact polynomial witnesses for every value of the denominator form. -/
theorem family (u v : ℤ) : IsSumOfThreeCubes ((denominator u v)^3*114) := by
  refine ⟨cubic 813905 (-1945452) 2555262 (-851278) u v,
    cubic (-650167) 635448 492282 (-745250) u v,
    cubic 416042 (-2047248) 1299738 (-804972) u v,?_⟩
  unfold denominator cubic
  ring

theorem no_fixed_prime (p : ℕ) (hp : p.Prime) :
    ∃ u v : ℤ, ¬(p:ℤ) ∣ denominator u v := by
  by_cases h : (p:ℤ) ∣ denominator (1:ℤ) 0
  · refine ⟨1,2,fun hd => ?_⟩
    have h1 : (p:ℤ) ∣ 1 := by
      rw [show (1:ℤ)=44125*denominator (1:ℤ) 0+5684*denominator (1:ℤ) 2 by
        norm_num [denominator,cubic]]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hd _)
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast h1))
  · exact ⟨1,0,h⟩

private theorem no_affine_root_41 : ∀ t : ZMod 41, denominator t 1 ≠ 0 := by
  decide +kernel

private theorem root_41 {u v : ZMod 41} (h : denominator u v=0) : u=0 ∧ v=0 := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  by_cases hz : v=0
  · subst v
    simp [denominator,cubic] at h
    exact ⟨h.resolve_left (show (143425 : ZMod 41) ≠ 0 by decide +revert),rfl⟩
  · exfalso
    apply no_affine_root_41 (u/v)
    unfold denominator cubic at *
    field_simp
    linear_combination h

/-- The associated polynomial is irreducible over the rational numbers. -/
theorem irreducible : Irreducible (denominator (X : ℚ[X]) 1) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (denominator (X : ℚ[X]) 1).natDegree = 3 := by
      unfold denominator cubic
      compute_degree!
    rw [h]; decide
  intro r hr
  have h : denominator r 1=0 := by
    simpa [IsRoot,denominator,cubic] using hr
  rw [← r.num_div_den] at h
  unfold denominator cubic at h
  have hden : (r.den : ℚ)≠0 := by exact_mod_cast r.den_ne_zero
  field_simp at h
  have he : denominator r.num (r.den : ℤ)=0 := by
    unfold denominator cubic
    exact_mod_cast (show (143425:ℚ)*(r.num:ℚ)^3+-586122*r.num^2*r.den+
      456452*r.num*r.den^2+-238800*r.den^3=0 by linear_combination h)
  have hm : denominator (r.num : ZMod 41) (r.den : ZMod 41)=0 := by
    unfold denominator cubic at *
    exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 41)) he
  obtain ⟨ha,hb⟩ := root_41 hm
  have hu : 41 ∣ r.num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 41).1 ha)
  have hv : 41 ∣ r.den := (CharP.cast_eq_zero_iff (ZMod 41) 41 _).1 hb
  exact (show ¬(41:ℕ) ∣ 1 by decide) (r.reduced ▸ Nat.dvd_gcd hu hv)

/-- Neither unit occurs as the displayed denominator. This addresses only
the displayed cubic values, since a common factor can cancel at a parameter. -/
theorem no_unit (u v : ℤ) : denominator u v ≠ 1 ∧ denominator u v ≠ -1 := by
  have h7 : ∀ s t : ZMod 7, denominator s t ≠ 1 ∧ denominator s t ≠ -1 := by
    decide +kernel
  obtain ⟨hp,hm⟩ := h7 u v
  constructor
  · intro h
    apply hp
    simpa [denominator,cubic] using congrArg (fun z : ℤ => (z : ZMod 7)) h
  · intro h
    apply hm
    simpa [denominator,cubic] using congrArg (fun z : ℤ => (z : ZMod 7)) h

end ThreeCubesResearch.BinaryTangent
