import Mathlib

/-! A pair of rational representations with explicit third coordinate for
every target, and the arithmetic of the affine-coordinate pencil. -/
namespace ThreeCubesResearch.AffineThirdCoordinate

def h (u : ℚ) : ℚ := u^2+u+1
def first (u : ℚ) : ℚ := 3-3/h u
def second (u : ℚ) : ℚ := 1-u+3*u/h u

theorem h_pos (u : ℚ) : 0<h u := by
  unfold h
  nlinarith [sq_nonneg (2*u+1)]

theorem nine_section (u : ℚ) : (first u)^3+(second u)^3+(u-1)^3=9*u := by
  have hn := ne_of_gt (h_pos u)
  unfold first second
  field_simp [hn]
  unfold h
  ring

theorem scaled_section (n e : ℚ) (he : e≠0) :
    let u := n/(9*e^3)
    (e*first u)^3+(e*second u)^3+(n/(9*e^2)-e)^3=n := by
  dsimp only
  have h₀ : n/(9*e^2)-e=e*(n/(9*e^3)-1) := by field_simp
  rw [h₀]
  simp only [mul_pow]
  calc
    _ = e^3*((first (n/(9*e^3)))^3+(second (n/(9*e^3)))^3+(n/(9*e^3)-1)^3) := by ring
    _ = n := by rw [nine_section]; field_simp

theorem integral_coordinate_of_nine (m : ℤ) :
    (∃ x y : ℚ, x^3+y^3+((m-1:ℤ):ℚ)^3=9*(m:ℚ)) ∧
    (∃ x y : ℚ, x^3+y^3+((m+1:ℤ):ℚ)^3=9*(m:ℚ)) := by
  constructor
  · exact ⟨_,_,by simpa using nine_section (m:ℚ)⟩
  · refine ⟨-first (-(m:ℚ)),-second (-(m:ℚ)),?_⟩
    push_cast
    linear_combination -nine_section (-(m:ℚ))

theorem denominator_forms {a b : ℤ} (cop : IsCoprime a b) :
    IsCoprime (a^2+a*b+b^2) (a^2-a*b+b^2) := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨h₁,h₂⟩
    have ha : a^2=0 := by nlinarith [sq_nonneg b]
    have hb : b^2=0 := by nlinarith [sq_nonneg a]
    rw [(pow_eq_zero_iff (by decide)).mp ha,(pow_eq_zero_iff (by decide)).mp hb] at cop
    obtain ⟨u,v,eq⟩ := cop
    norm_num at eq
  intro p hp hu hv
  have diff : p ∣ 2*a*b := by
    rw [show 2*a*b=(a^2+a*b+b^2)-(a^2-a*b+b^2) by ring]
    exact dvd_sub hu hv
  have nodiv (ha : p∣a) (hb : p∣b) : False :=
    hp.not_isUnit (cop.isUnit_of_dvd' ha hb)
  have no_a (ha : p∣a) : False := by
    have hb2 : p∣b^2 := by
      rw [show b^2=(a^2+a*b+b^2)-(a^2+a*b) by ring]
      exact dvd_sub hu (dvd_add (dvd_pow ha (by decide : 2≠0)) (dvd_mul_of_dvd_left ha b))
    exact nodiv ha (hp.dvd_of_dvd_pow hb2)
  have no_b (hb : p∣b) : False := by
    have ha2 : p∣a^2 := by
      rw [show a^2=(a^2+a*b+b^2)-(a*b+b^2) by ring]
      exact dvd_sub hu (dvd_add (dvd_mul_of_dvd_right hb a) (dvd_pow hb (by decide : 2≠0)))
    exact nodiv (hp.dvd_of_dvd_pow ha2) hb
  rcases hp.dvd_mul.mp diff with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · have twoPrime : Prime (2:ℤ) := by norm_num
      have ass := hp.associated_of_dvd twoPrime h
      have eh := ass.dvd_iff_dvd_left.mp hu
      have residues : ∀ x y : ZMod 2, x^2+x*y+y^2=0 → x=0 ∧ y=0 := by decide
      have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 eh
      push_cast at red
      obtain ⟨ra,rb⟩ := residues a b red
      exact nodiv (ass.dvd_iff_dvd_left.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ra))
        (ass.dvd_iff_dvd_left.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 rb))
    · exact no_a h
  · exact no_b h

theorem hessian_identity {R : Type*} [CommRing R] (z : R) :
    (36*(z^3+6*z^2+9*z+3))^2 =
       (12*(z^2+3*z+3))^3-432*(-z^3+9*z+9)^2 := by ring

def intNorm (u : ℤ) := u^2+u+1

private theorem cleared_section (u : ℤ) :
    (3*intNorm u-3)^3+((1-u)*intNorm u+3*u)^3+((u-1)*intNorm u)^3=
      9*u*(intNorm u)^3 := by unfold intNorm; ring

/-- Integral numerators witnessing both rational triples with positive,
coprime common denominators. The exact denominators divide these. -/
theorem coprime_pair (u : ℤ) :
    0 < intNorm u ∧ 0 < intNorm (-u) ∧ IsCoprime (intNorm u) (intNorm (-u)) ∧
      (∃ a b : ℤ, a^3+b^3+((u-1)*intNorm u)^3=9*u*(intNorm u)^3) ∧
      (∃ c d : ℤ, c^3+d^3+((u+1)*intNorm (-u))^3=9*u*(intNorm (-u))^3) := by
  have pos (w : ℤ) : 0 < intNorm w := by
    unfold intNorm
    nlinarith [sq_nonneg (2*w+1)]
  have cop := denominator_forms (a:=u) (b:=1) isCoprime_one_right
  refine ⟨pos u,pos (-u),?_,⟨_,_,cleared_section u⟩,?_⟩
  · simpa [intNorm,sub_eq_add_neg] using cop
  · refine ⟨-(3*intNorm (-u)-3),-((1-(-u))*intNorm (-u)+3*(-u)),?_⟩
    linear_combination -(cleared_section (-u))

#print axioms integral_coordinate_of_nine
#print axioms denominator_forms
#print axioms scaled_section
#print axioms coprime_pair
end ThreeCubesResearch.AffineThirdCoordinate
