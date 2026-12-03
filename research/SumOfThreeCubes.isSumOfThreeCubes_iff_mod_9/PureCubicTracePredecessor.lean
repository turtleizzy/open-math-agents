import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace ThreeCubesResearch.PureCubicTracePredecessor

def q {K : Type*} [CommRing K] (x y : K) := x^2-2*x*y+4*y^2
def rt {K : Type*} [CommRing K] (r s : K) := r*(r^3-8*s^3)
def st {K : Type*} [CommRing K] (r s : K) := -2*s*(r^3-2*s^3)
def ft {K : Type*} [CommRing K] (r s : K) := r^3+4*s^3

theorem tangent_level {K : Type*} [CommRing K] (r s : K) :
    (rt r s)^3-4*(st r s)^3=(r^3-4*s^3)*(ft r s)^3 := by
  unfold rt st ft
  ring

theorem inverse_equation {K : Type*} [Field K] (t b : K) (hc : (2:K)≠0) (h : t^3≠2) :
    b=rt t 1/st t 1 ↔ t^4+2*b*t^3-8*t-4*b=0 := by
  have h2 : t^3-2≠0 := sub_ne_zero.mpr h
  have hs : st t 1≠0 := by simpa [st] using mul_ne_zero (neg_ne_zero.mpr hc) h2
  rw [eq_div_iff hs]
  unfold rt st
  constructor <;> intro hyp <;> linear_combination -hyp

theorem reduced_norm {K : Type*} [CommRing K] (r s : K) :
    q (r^3) (s^3)=(r^3-s^3)^2+3*s^6 ∧
    4*q (r^3) (s^3)=(r^3-4*s^3)^2+3*r^6 := by
  unfold q
  exact ⟨by ring,by ring⟩

theorem exceptional_elimination {K : Type*} [CommRing K] (z : K) :
    q (z*(z-8)^3) (-8*(z-2)^3) - 3456*(51*z+58) =
      q z 1*(z^6-30*z^5+672*z^4-6280*z^3+30192*z^2-62976*z-46016) ∧
    51^2*q z 1-(51*z+58)*(51*z-160)=4*7*19*37 := by
  unfold q
  exact ⟨by ring,by ring⟩

theorem cubic_seven : ∀ x : ZMod 7, q (x^3) 1=0 → x^3=6 := by decide
theorem cubic_thirteen : ∀ x : ZMod 13, q (x^3) 1=0 → x^3=8 := by decide
theorem no_nineteen : ∀ x : ZMod 19, q (x^3) 1≠0 := by decide
theorem no_thirtyseven : ∀ x : ZMod 37, q (x^3) 1≠0 := by decide

def smallD (r s : ℤ) := (r*s).natAbs * (q (r^3) (s^3)).natAbs /
  (3*(if r % 2=0 then 8 else 1))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem small_growth : ∀ (i j : Fin 13),
    let r:ℤ:=(i.val:ℤ)-6
    let s:ℤ:=(j.val:ℤ)-6
    let g:ℤ:=if r%2=0 then 4 else 1
    r≠0 → s≠0 → r%3≠0 → (r-s)%3=0 → r.natAbs.Coprime s.natAbs →
      smallD r s < ((ft r s)/g).natAbs * smallD ((rt r s)/g) ((st r s)/g) := by decide

/-- An ordinary rational point of the 3-isogeny cover supplies the fixed-level seed. -/
theorem isogeny_supplier (n : ℚ) :
    (∃ v c : ℚ, v≠0 ∧ v^3-4*c^3=n) ↔
    (∃ X Y v : ℚ, v≠0 ∧ Y= -4*v^3 ∧ Y^2+4*n*Y=X^3) := by
  constructor
  · rintro ⟨v,c,hv,hn⟩
    exact ⟨4*v*c,-4*v^3,v,hv,rfl,by linear_combination 16*v^3*hn⟩
  · rintro ⟨X,_,v,hv,rfl,h⟩
    refine ⟨v,X/(4*v),hv,?_⟩
    field_simp
    linear_combination h

/-- The uniform height bounds force strict decrease in the reverse direction. -/
theorem large_growth (h k d e : ℝ) (h7 : 7≤h) (hk : h^4≤81*k)
    (hke : k^7≤32*e) (hd : d≤5*h^9) : d<e := by
  have hp : 0<h := by linarith
  have h19 : 160*(81:ℝ)^7<h^19 := calc
    160*(81:ℝ)^7 < 7^19 := by norm_num
    _ ≤ h^19 := by gcongr
  have hlow := mul_lt_mul_of_pos_right h19 (pow_pos hp 9)
  have hhigh : h^28≤81^7*(32*e) := calc
    h^28=(h^4)^7 := by ring
    _ ≤ (81*k)^7 := by gcongr
    _ = 81^7*k^7 := by ring
    _ ≤ 81^7*(32*e) := by gcongr
  ring_nf at hlow hhigh
  linarith only [hlow,hhigh,hd]

end ThreeCubesResearch.PureCubicTracePredecessor

#print axioms ThreeCubesResearch.PureCubicTracePredecessor.tangent_level
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.inverse_equation
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.reduced_norm
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.exceptional_elimination
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.cubic_seven
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.cubic_thirteen
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.no_nineteen
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.no_thirtyseven
#print axioms ThreeCubesResearch.PureCubicTracePredecessor.small_growth

#print axioms ThreeCubesResearch.PureCubicTracePredecessor.isogeny_supplier

#print axioms ThreeCubesResearch.PureCubicTracePredecessor.large_growth
