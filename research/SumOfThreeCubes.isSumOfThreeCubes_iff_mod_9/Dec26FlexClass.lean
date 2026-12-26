import Dec26FlexMordell
import Dec26SexticWide

/-! The free sextic selects the cube class of the Mordell coefficient. -/
namespace ThreeCubesResearch.Flex
open SexticCubic

def skew (h g q : ℚ) := 2*h*q+g
def first (h g q : ℚ) := q^4+q*skew h g q
def second (h g q : ℚ) := 8*q^6+12*q^3*skew h g q+3*skew h g q^2
def rad (h g q : ℚ) := 8*q^3+9*skew h g q

theorem line_data (h g q : ℚ) :
    form (first h g q) (second h g q) (q^2)=0 ∧
    delta (first h g q) (second h g q)=skew h g q^3*rad h g q ∧
    let l := q^2+h
    4*l^3-12*l*first h g q+second h g q=4*h^3+3*g^2 := by
  dsimp [form,delta,first,second,skew,rad]
  constructor
  · ring
  constructor <;> ring

def HasClass (a h g : ℚ) : Prop :=
  ∃ q t : ℚ, t≠0 ∧ delta (first h g q) (second h g q)=a*t^3

theorem aux_iff_class {n s z d : ℚ} (hn : ∀ t : ℚ, n≠t^3) (hs : s≠0) :
    Aux n (-s) z d ↔ HasClass (-n) (s*z) (s^2*d) := by
  constructor
  · rintro ⟨u,v,e⟩
    have hv : v≠0 := by
      rintro rfl
      apply hn (-u)
      apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℚ)≠0) hs)
      linear_combination -e
    let r := -3*s/v
    have nr : r≠0 := div_ne_zero (mul_ne_zero (by decide) hs) hv
    have hr : r*v= -3*s := div_mul_cancel₀ _ hv
    let q := r*u/2
    have eq : rad (s*z) (s^2*d) q= -n*r^3 := by
      unfold rad skew q
      apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℚ)≠0) hs)
      linear_combination -r^3*e+
        (d*((r*v)^2-3*s*(r*v)+9*s^2)-3*z*r*u*(r*v-3*s))*hr
    have hk : skew (s*z) (s^2*d) q≠0 := by
      intro h
      unfold rad at eq
      rw [h] at eq
      apply hn (-2*q/r)
      field_simp
      linear_combination eq
    refine ⟨q,skew (s*z) (s^2*d) q*r,mul_ne_zero hk nr,?_⟩
    rw [(line_data _ _ _).2.1,eq]
    ring
  · rintro ⟨q,t,nt,e⟩
    have nn : n≠0 := by simpa using hn 0
    rw [(line_data _ _ _).2.1] at e
    let r := skew (s*z) (s^2*d) q
    change r^3*rad (s*z) (s^2*d) q= -n*t^3 at e
    have nr : r≠0 := by
      intro h
      apply mul_ne_zero (neg_ne_zero.mpr nn) (pow_ne_zero 3 nt)
      rw [←e,h]
      ring
    refine ⟨2*q*r/t,-3*s*r/t,?_⟩
    unfold rad skew at e
    field_simp
    linear_combination -e

theorem wide_iff_class {n s z d : ℚ} (hn : ∀ t : ℚ, n≠t^3) (hs : s≠0)
    (he : 2*(-s)^3+9*n≠0) :
    Wide n (-s) z d ↔ 4*z^3+3*s*d^2=4*n-s^3 ∧ HasClass (-n) (s*z) (s^2*d) := by
  rw [wide_iff hn (neg_ne_zero.mpr hs) he,aux_iff_class hn hs]
  exact and_congr (by constructor <;> intro h <;> linear_combination h) Iff.rfl

#print axioms line_data
#print axioms aux_iff_class
#print axioms wide_iff_class

end ThreeCubesResearch.Flex
