import Mathlib.Tactic

/-! Algebra and specialization of the degree-three section of a moving
sum plane whose target is quadratic in its total. -/
namespace ThreeCubesResearch.QuadraticTotalSections

def target {F : Type*} [Field F] (s b h : F) : F :=
  (3*b-2*h)*s*(s-b)+b^3-h^3/3

/-- The section makes both its total and its cube sum explicit. -/
theorem section_identity {F : Type*} [Field F] [CharZero F] {s b h : F}
    (hh : h ≠ 0) (hu : s-b ≠ 0) :
    let a := (s-b)^2/h
    let c := h^2/(3*(s-b))
    (s+a)+(-s-a-c)+(s+c)=s ∧
      (s+a)^3+(-s-a-c)^3+(s+c)^3=target s b h ∧
      a/c=3*((s-b)/h)^3 := by
  dsimp [target]
  constructor
  · ring
  constructor <;> field_simp
  all_goals ring

/-- Once the poles are known, cancelling the cubic term forces the
companion coefficient. -/
theorem leading_term {F : Type*} [Field F] [CharZero F] {a k : F}
    (leading : -3*a^2*k=1) : a ≠ 0 ∧ k= -1/(3*a^2) := by
  have ha : a≠0 := by rintro rfl; norm_num at leading
  refine ⟨ha,?_⟩
  field_simp
  linear_combination -leading

/-- The two leading coefficients of a genuine quadratic recover both
parameters, including their signs. -/
theorem recover_parameters {c d b h : ℚ} (hc : c≠0)
    (quad : c=3*b-2*h) (lin : d= -b*c) :
    b= -d/c ∧ h=(3*b-c)/2 := by
  constructor
  · field_simp; linarith
  · linarith

/-- Integral coordinates of the generator are equivalent to two
integer offsets. -/
theorem integral_iff (s : ℤ) (a c : ℚ) :
    (∃ x y z : ℤ, (x:ℚ)=s+a ∧ (y:ℚ)= -s-a-c ∧ (z:ℚ)=s+c) ↔
      (∃ u : ℤ, (u:ℚ)=a) ∧ (∃ v : ℤ, (v:ℚ)=c) := by
  constructor
  · rintro ⟨x,y,z,hx,_,hz⟩
    exact ⟨⟨x-s,by push_cast; linarith⟩,⟨z-s,by push_cast; linarith⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨s+u,-s-u-v,s+v,by push_cast; ring,by push_cast; ring,by push_cast; ring⟩

theorem finite_window {s b h : ℚ} {v : ℤ} (hu : s-b≠0) (hh : h≠0)
    (offset : (v:ℚ)=h^2/(3*(s-b))) : |s-b|≤h^2/3 := by
  have eq : (v:ℚ)*(s-b)=h^2/3 := by
    rw [offset]; field_simp
  have vn : v≠0 := by
    rintro rfl
    simp at eq
    nlinarith [sq_pos_of_ne_zero hh]
  have av : (1:ℤ)≤|v| := by
    have := abs_pos.mpr vn
    omega
  have avq : (1:ℚ)≤|(v:ℚ)| := by exact_mod_cast av
  have prod := congrArg abs eq
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤h^2/3)] at prod
  nlinarith [mul_nonneg (sub_nonneg.mpr avq) (abs_nonneg (s-b))]

private theorem units_at_three (x y z : ZMod 9)
    (hard : x^3+y^3+z^3=3 ∨ x^3+y^3+z^3=6) :
    (x+y)^3≠0 ∧ (y+z)^3≠0 := by
  exact (by decide : ∀ a b c : ZMod 9, a^3+b^3+c^3=3 ∨ a^3+b^3+c^3=6 →
    (a+b)^3≠0 ∧ (b+c)^3≠0) x y z hard

private theorem impossible_ratio (a c k l : ZMod 9)
    (ha : a^3≠0) (hc : c^3≠0) (e : a*l^3=3*c*k^3) :
    k^3=0 ∧ l^3=0 := by
  exact (by decide : ∀ A C K L : ZMod 9, A^3≠0 → C^3≠0 →
    A*L^3=3*C*K^3 → K^3=0 ∧ L^3=0) a c k l ha hc e

/-- A ratio of two complementary pair sums of an integral triple at
a hard residue can never be three times a rational cube. The last
hypothesis is the primitiveness at 3 of a numerator and denominator. -/
theorem hard_residue_exclusion {x y z k l : ℤ}
    (hard : (x^3+y^3+z^3)%9=3 ∨ (x^3+y^3+z^3)%9=6)
    (prim : ¬(3∣k ∧ 3∣l)) : (x+y)*l^3≠3*(y+z)*k^3 := by
  intro eq
  have hs : ((x:ZMod 9)^3+y^3+z^3=3 ∨ (x:ZMod 9)^3+y^3+z^3=6) := by
    rcases hard with e|e
    · left; symm; exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by omega :
        (9:ℤ) ∣ x^3+y^3+z^3-3)
    · right; symm; exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by omega :
        (9:ℤ) ∣ x^3+y^3+z^3-6)
  have h := units_at_three _ _ _ hs
  have e9 : ((x+y:ℤ):ZMod 9)*((l:ZMod 9)^3)=3*((y+z:ℤ):ZMod 9)*((k:ZMod 9)^3) := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 9)) eq
  push_cast at e9
  obtain ⟨hk,hl⟩ := impossible_ratio _ _ _ _ h.1 h.2 e9
  have cube_zero (t : ℤ) (ht : (t:ZMod 9)^3=0) : 3∣t := by
    have e3 : (t:ZMod 3)^3=0 := by
      simpa using congrArg (ZMod.castHom (by decide : 3∣9) (ZMod 3)) ht
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 (eq_zero_of_pow_eq_zero e3)
  exact prim ⟨cube_zero _ hk,cube_zero _ hl⟩

/-- One member of the quadratic family has a rational mark of exact
denominator three on an integral total at target 30. -/
theorem example_thirty :
    (13/3:ℚ)-22/3+7=4 ∧ (13/3:ℚ)^3+(-22/3:ℚ)^3+7^3=30 ∧
      target (4:ℚ) 3 3=30 := by norm_num [target]

end ThreeCubesResearch.QuadraticTotalSections
