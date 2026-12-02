import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Rational division of the Richmond point on its fixed third-coordinate
fiber. The isogeny has no rational preimage. The halving ratio has exactly
three integral specializations. -/

namespace ThreeCubesResearch.RichmondFiberDivision
open Polynomial

def M {R : Type*} [CommRing R] (t : R) := 9*t-(t+1)^3
def D {R : Type*} [CommRing R] (t : R) := t^2-t+1
def U {R : Type*} [CommRing R] (t : R) := 3*t-1-t^3
def V {R : Type*} [CommRing R] (t : R) := 3*t*(1-t)

/-- Richmond's pair has denominator `D` on `u³+v³=M`. Its Mordell point
has X-coordinate `12D` and Y-coordinate `−36(t³−3t²+1)`. -/
theorem mordell_coordinates (t : ℤ) :
    (U t)^3+(V t)^3=M t*(D t)^3 ∧ U t+V t=M t ∧
      U t-V t= -(t^3-3*t^2+1) ∧
      (-36*(t^3-3*t^2+1))^2=(12*D t)^3-432*(M t)^2 := by
  unfold U V M D; exact ⟨by ring,by ring,by ring,by ring⟩

private theorem no_integral_preimage (t x : ℤ) : x^3-12*D t*x^2+64*(M t)^2≠0 := by
  intro h
  have tab : ∀ a b : ZMod 9, b^3-12*D a*b^2+64*(M a)^2=0 → a=2 ∨ a=5 ∨ a=8 := by decide +kernel
  have e9 : (x:ZMod 9)^3-12*D (t:ZMod 9)*(x:ZMod 9)^2+64*(M (t:ZMod 9))^2=0 := by
    unfold D M at h ⊢; exact_mod_cast congrArg (Int.castRingHom (ZMod 9)) h
  have ht : 3∣t+1 := by
    rcases tab t x e9 with a|a|a
    · have e := (ZMod.intCast_eq_intCast_iff t 2 9).1 a; change t%9=2 at e; omega
    · have e := (ZMod.intCast_eq_intCast_iff t 5 9).1 a; change t%9=5 at e; omega
    · have e := (ZMod.intCast_eq_intCast_iff t 8 9).1 a; change t%9=8 at e; omega
  obtain ⟨k,hk⟩ := ht
  have ht : t=3*k-1 := by omega
  subst t
  have ex : (x:ZMod 3)^3=0 := by
    apply (show ∀ b c : ZMod 3, b^3-12*D (3*c-1)*b^2+64*(M (3*c-1))^2=0 → b^3=0 by decide +kernel) (x:ZMod 3) (k:ZMod 3)
    unfold D M at h ⊢; exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) h
  have hx : (3:ℤ)∣x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simpa using ex)
  obtain ⟨a,rfl⟩ := hx
  have ha : a^3-4*D (3*k-1)*a^2+192*(3*k-1-3*k^3)^2=0 := by
    have e : 27*(a^3-4*D (3*k-1)*a^2+192*(3*k-1-3*k^3)^2)=0 := by
      unfold D M at h; unfold D; linear_combination h
    linarith only [e]
  have ea : (a:ZMod 9)^3-4*D (3*(k:ZMod 9)-1)*(a:ZMod 9)^2+192*(3*(k:ZMod 9)-1-3*(k:ZMod 9)^3)^2=0 := by
    unfold D at ha ⊢; exact_mod_cast congrArg (Int.castRingHom (ZMod 9)) ha
  exact (show ∀ b c : ZMod 9, b^3-4*D (3*c-1)*b^2+192*(3*c-1-3*c^3)^2≠0 by decide +kernel) a k ea

/-- The X-coordinate equation of the rational 3-isogeny to Richmond's
Mordell model has no root over the rationals, for every integer parameter. -/
theorem no_isogeny_preimage (t : ℤ) (x : ℚ) :
    x^3-12*((D t:ℤ):ℚ)*x^2+64*((M t:ℤ):ℚ)^2≠0 := by
  intro h
  let f : ℤ[X] := X^3-C (12*D t)*X^2+C (64*(M t)^2)
  have root : f.aeval x=0 := by
    simpa [f,show (aeval x) (12:ℤ[X])=(12:ℚ) from map_ofNat _ _,show (aeval x) (64:ℤ[X])=(64:ℚ) from map_ofNat _ _] using h
  obtain ⟨a,ha,_⟩ := exists_integer_of_is_root_of_monic (show f.Monic by dsimp [f]; monicity!) root
  change x=(a:ℚ) at ha
  rw [ha] at h
  exact no_integral_preimage t a (by exact_mod_cast h)

/-- The rational ratio `r` of a half satisfies this equation by the tangent
formula on the Fermat cubic. -/
def halfEquation (r t : ℚ) :=
  -(2*r^3+1)*V t-r*(r^3+2)*U t

/-- A rational point on the halving curve has a rational parameter `k`.
The two polynomials A and B form the degree-one subresultant of
`k(k³+2)−t(2(k+1)³−1)` and `r(k³−3k−1)+3k(k+1)`. -/
private theorem parameter {r t : ℚ} (h : halfEquation r t=0) :
    ∃ k : ℚ, k*(k^3+2)=t*(2*(k+1)^3-1) := by
  let A : ℚ := (-2*t^2 - 5*t + 2) * r^3
      + (2*t^2 - 7*t - 1) * r^2
      + (-4*t^2 + t + 1) * r
      + (-3*(2*t - 1))
  let B : ℚ := (1 - 3*t) * r^3
      + (-2*t - 1) * r^2
      + (-2*t^2 - 2*t + 1) * r
      + (-3*t)
  have An : A≠0 := by
    intro zero
    have pos : 0<3*(t^2-t+1)^4 := by
      have : 0<t^2-t+1 := by nlinarith [sq_nonneg (2*t-1)]
      positivity
    have e : 3*(t^2-t+1)^4=0 := by
      dsimp [A] at zero; unfold halfEquation U V at h
      linear_combination ((-(2*t^2 + 5*t - 2)*(16*t^8 + 104*t^7 + 136*t^6 - 127*t^5 - 101*t^4 + 104*t^3 - 20*t^2 - 4*t + 1)) * r^2
      + (32*t^10 + 144*t^9 - 88*t^8 - 458*t^7 + 599*t^6 + 10*t^5 - 451*t^4 + 346*t^3 - 118*t^2 + 21*t - 1) * r
      + (-64*t^10 - 448*t^9 - 592*t^8 + 952*t^7 + 755*t^6 - 1328*t^5 + 404*t^4 + 172*t^3 - 142*t^2 + 36*t - 5))*h + ((-(t^3 - 3*t + 1)*(16*t^8 + 104*t^7 + 136*t^6 - 127*t^5 - 101*t^4 + 104*t^3 - 20*t^2 - 4*t + 1)) * r^3
      + (-6*t*(12*t^9 + 66*t^8 + 24*t^7 - 177*t^6 + 70*t^5 + 104*t^4 - 116*t^3 + 49*t^2 - 10*t + 1)) * r^2
      + (3*(36*t^9 + 162*t^8 - 18*t^7 - 335*t^6 + 252*t^5 + 15*t^4 - 88*t^3 + 42*t^2 - 9*t + 1)) * r
      + (-32*t^11 - 208*t^10 - 176*t^9 + 684*t^8 + 243*t^7 - 918*t^6 + 402*t^5 + 93*t^4 - 120*t^3 + 37*t^2 - 7*t + 1))*zero
    exact (ne_of_gt pos) e
  refine ⟨-B/A,?_⟩
  field_simp
  dsimp [B,A]; unfold halfEquation U V at h
  linear_combination ((-16*t^6 - 16*t^5 + 184*t^4 + 184*t^3 - 315*t^2 + 123*t - 15) * r^8
      + (4*(16*t^6 + 4*t^5 + 2*t^4 + 224*t^3 - 84*t^2 - 24*t + 9)) * r^7
      + (-2*(64*t^6 - 192*t^5 - 372*t^4 - 2*t^3 - 21*t^2 - 69*t + 33)) * r^6
      + (4*(48*t^6 - 132*t^5 + 312*t^4 + 353*t^3 - 373*t^2 + 94*t + 7)) * r^5
      + (-144*t^6 + 1104*t^5 - 648*t^4 + 1000*t^3 - 149*t^2 - 235*t + 11) * r^4
      + (4*(24*t^6 - 132*t^5 + 576*t^4 - 251*t^3 - 189*t^2 + 114*t - 17)) * r^3
      + (18*(24*t^5 - 48*t^4 + 96*t^3 - 73*t^2 + 9*t + 1)) * r^2
      + (324*t^2*(t - 1)*(2*t - 1)) * r
      + (27*(12*t^3 - 21*t^2 + 9*t - 1)))*h

private theorem integral_values (t : ℤ) {k : ℚ} (h : k*(k^3+2)=(t:ℚ)*(2*(k+1)^3-1)) :
    t=0 ∨ t=1 ∨ t= -4 := by
  let f : ℤ[X] := X^4-C (2*t)*X^3-C (6*t)*X^2+C (2-6*t)*X-C t
  have root : f.aeval k=0 := by
    simp [f,show (aeval k) (6:ℤ[X])=(6:ℚ) from map_ofNat _ _,show (aeval k) (2:ℤ[X])=(2:ℚ) from map_ofNat _ _]
    linear_combination h
  obtain ⟨a,ha,_⟩ := exists_integer_of_is_root_of_monic (show f.Monic by dsimp [f]; monicity!) root
  change k=(a:ℚ) at ha
  rw [ha] at h
  have ea : a*(a^3+2)=t*(2*(a+1)^3-1) := by exact_mod_cast h
  let d := 2*(a+1)^3-1
  have div : d∣9 := ⟨(-12*a^2-32*a-28)*t+(6*a^3-2*a^2+2*a+9),by dsimp [d]; linear_combination (-12*a^2-32*a-28)*ea⟩
  have dp : d≤9 := Int.le_of_dvd (by decide) div
  have dn : -d≤9 := Int.le_of_dvd (by decide) (neg_dvd.mpr div)
  dsimp [d] at dp dn
  have lo : -2≤a := by
    by_contra! e
    have ea : a+1≤ -2 := by omega
    have hh := pow_le_pow_left₀ (show (0:ℤ)≤2 by decide) (by linarith : 2≤ -(a+1)) 3
    nlinarith
  have hi : a≤0 := by
    by_contra! e
    have hh := pow_le_pow_left₀ (show (0:ℤ)≤2 by decide) (by omega : 2≤a+1) 3
    nlinarith
  interval_cases a <;> norm_num at ea <;> omega

/-- Every rational halving ratio for an integer Richmond parameter belongs
to the three exceptional specializations. Each occurs. -/
theorem halving_ratio_iff (t : ℤ) : (∃ r : ℚ, halfEquation r t=0) ↔ t=0 ∨ t=1 ∨ t= -4 := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨k,hk⟩ := parameter h
    exact integral_values t hk
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by norm_num [halfEquation,U,V]⟩
    · exact ⟨0,by norm_num [halfEquation,U,V]⟩
    · exact ⟨2,by norm_num [halfEquation,U,V]⟩

/-- Existence of a rational affine pair whose standard doubling formula
is the fixed Richmond point. This includes the point in the ratio chart at
infinity and verifies the actual preimages at the three specializations. -/
def HasHalf (t : ℤ) : Prop :=
  ∃ a b : ℚ, a^3+b^3=M (t:ℚ) ∧ a^3-b^3≠0 ∧
    D (t:ℚ)*(-b*(2*a^3+b^3))=U (t:ℚ)*(a^3-b^3) ∧
    D (t:ℚ)*(a*(a^3+2*b^3))=V (t:ℚ)*(a^3-b^3)

theorem hasHalf_iff (t : ℤ) : HasHalf t ↔ t=0 ∨ t=1 ∨ t= -4 := by
  constructor
  · rintro ⟨a,b,_,nonzero,hA,hB⟩
    have bn : b≠0 := by
      rintro rfl
      have un : U (t:ℚ)=0 := ((mul_eq_zero.mp (by simpa using hA.symm : U (t:ℚ)*(a^3-0^3)=0))).resolve_right nonzero
      have ui : U t=0 := by unfold U at un ⊢; exact_mod_cast un
      have e : U (t:ZMod 2)=0 := by unfold U at ui ⊢; exact_mod_cast congrArg (Int.castRingHom (ZMod 2)) ui
      exact (show ∀ t : ZMod 2, U t≠0 by decide +kernel) _ e
    have nz : D (t:ℚ)≠0 := by unfold D; nlinarith [sq_nonneg (2*(t:ℚ)-1)]
    apply (halving_ratio_iff t).1
    refine ⟨a/b,?_⟩
    unfold halfEquation; field_simp
    apply mul_left_cancel₀ nz
    linear_combination V (t:ℚ)*hA-U (t:ℚ)*hB
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,-1,by norm_num [M],by norm_num,by norm_num [D,U],by norm_num [D,V]⟩
    · exact ⟨0,1,by norm_num [M],by norm_num,by norm_num [D,U],by norm_num [D,V]⟩
    · exact ⟨-2,-1,by norm_num [M],by norm_num,by norm_num [D,U],by norm_num [D,V]⟩

end ThreeCubesResearch.RichmondFiberDivision
