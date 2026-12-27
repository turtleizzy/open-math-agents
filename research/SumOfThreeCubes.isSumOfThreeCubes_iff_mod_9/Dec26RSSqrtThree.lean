import Dec26RSMinus
import Mathlib.NumberTheory.Zsqrtd.Basic

/-! Coprime cube extraction in Z[√3]. We use a Euclidean division step
and an elementary descent on the imaginary coefficient of a unit. -/
namespace ThreeCubesResearch.RaySufficiency.SqrtThree

open Zsqrtd
abbrev R := Zsqrtd 3

local instance : Nonsquare 3 := by
  refine ⟨fun n h => ?_⟩
  by_cases hn : n ≤ 1
  · interval_cases n <;> contradiction
  · nlinarith

theorem norm_ne {z : R} (hz : z≠0) : z.norm≠0 := by
  intro h
  apply hz
  exact (Zsqrtd.norm_eq_zero (d:=3) (by
    intro n hn
    have ht : -1 ≤ n ∧ n ≤ 1 := by
      constructor <;> by_contra! hk <;> nlinarith
    obtain ⟨ha,hb⟩ := ht
    interval_cases n <;> contradiction) z).mp h

theorem round_pos (a : ℤ) {b : ℤ} (hb : 0<b) :
    ∃ k : ℤ, 4*(a-b*k)^2 ≤ b^2 := by
  let k := (2*a+b)/(2*b)
  refine ⟨k,?_⟩
  have h := Int.emod_add_mul_ediv (2*a+b) (2*b)
  have hp : 0 < 2*b := by linarith
  have hu := Int.emod_lt_of_pos (2*a+b) hp
  have hl := Int.emod_nonneg (2*a+b) hp.ne'
  have h₁ : 0 ≤ b-2*(a-b*k) := by dsimp [k];linarith
  have h₂ : 0 ≤ b+2*(a-b*k) := by dsimp [k];linarith
  nlinarith [mul_nonneg h₁ h₂]

theorem round_ne (a : ℤ) {b : ℤ} (hb : b≠0) :
    ∃ k : ℤ, 4*(a-b*k)^2 ≤ b^2 := by
  rcases lt_or_gt_of_ne hb with hl|hl
  · obtain ⟨k,hk⟩ := round_pos a (neg_pos.mpr hl)
    exact ⟨-k,by nlinarith⟩
  · exact round_pos a hl

theorem divstep (a b : R) (hb : b≠0) :
    ∃ q : R, (a-b*q).norm.natAbs < b.norm.natAbs := by
  let w := a*star b
  have hn := norm_ne hb
  obtain ⟨x,hx⟩ := round_ne w.re hn
  obtain ⟨y,hy⟩ := round_ne w.im hn
  let q : R := ⟨x,y⟩
  refine ⟨q,?_⟩
  have he : (a-b*q)*star b=w-(b.norm:R)*q := by
    rw [norm_eq_mul_conj]
    dsimp [w]
    ring
  have h : |((a-b*q)*star b).norm| < b.norm^2 := by
    rw [he, norm_def]
    simp only [re_sub, im_sub, re_mul, im_mul, re_intCast, im_intCast,
      mul_zero, zero_mul, add_zero]
    change |(w.re-b.norm*x)*(w.re-b.norm*x)-3*(w.im-b.norm*y)*(w.im-b.norm*y)| < _
    rw [abs_lt]
    constructor <;> nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (w.re-b.norm*x),
      sq_nonneg (w.im-b.norm*y)]
  rw [norm_mul,norm_conj,abs_mul,←sq_abs b.norm,sq] at h
  have h' := lt_of_mul_lt_mul_right h (abs_nonneg b.norm)
  rw [←Int.natCast_natAbs, ←Int.natCast_natAbs] at h'
  exact_mod_cast h'

theorem bezout (x y : R) :
    ∃ g : R, g∣x ∧ g∣y ∧ ∃ a b : R, a*x+b*y=g := by
  by_cases h : y=0
  · exact ⟨x,dvd_refl _,by rw [h];exact dvd_zero _,1,0,by ring⟩
  obtain ⟨q,hq⟩ := divstep x y h
  obtain ⟨g,hy,hr,a,b,hg⟩ := bezout y (x-y*q)
  refine ⟨g,?_,hy,b,a-b*q,?_⟩
  · convert dvd_add hr (dvd_mul_of_dvd_left hy q) using 1
    ring
  · linear_combination hg
termination_by y.norm.natAbs

theorem cube_factor {K : Type*} [CommRing K] [IsDomain K] {x y z g : K}
    (hx : x≠0) (hy : y≠0) (cp : IsCoprime x y) (h : x*y=z^3)
    (dy : g∣y) (dz : g∣z) (hb : ∃ a b : K, a*y+b*z=g) :
    ∃ u w : K, x=u*w^3 ∧ IsUnit u := by
  obtain ⟨s,hs⟩ := dy
  obtain ⟨w,hw⟩ := dz
  obtain ⟨a,b,hb⟩ := hb
  have hg : g≠0 := by intro e; rw [hs,e,zero_mul] at hy; contradiction
  have hsw : IsCoprime s w := by
    refine ⟨a,b,?_⟩
    apply mul_left_cancel₀ hg
    rw [hs,hw] at hb
    linear_combination hb
  have he : x*s=g^2*w^3 := by
    apply mul_left_cancel₀ hg
    rw [hs,hw] at h
    linear_combination h
  obtain ⟨u,hu⟩ := hsw.symm.pow_left.dvd_of_dvd_mul_right
    (show w^3∣x*s from ⟨_,he.trans (mul_comm _ _)⟩)
  have hw0 : w≠0 := by
    intro hw0
    rw [hw0,zero_pow (by decide : 3≠0),mul_zero] at he
    have hs' : s≠0 := by intro e; rw [hs,e,mul_zero] at hy;contradiction
    exact hx ((mul_eq_zero.mp he).resolve_right hs')
  refine ⟨u,w,hu.trans (mul_comm _ _),?_⟩
  have he' : u*s=g^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hw0)
    rw [hu] at he
    linear_combination he
  exact (show IsCoprime x (y^2) from cp.pow_right).isUnit_of_dvd' ⟨_,hu.trans (mul_comm _ _)⟩
    ⟨s^3,by rw [hs];linear_combination -s^2*he'⟩

#print axioms divstep
#print axioms bezout
#print axioms cube_factor

end ThreeCubesResearch.RaySufficiency.SqrtThree
