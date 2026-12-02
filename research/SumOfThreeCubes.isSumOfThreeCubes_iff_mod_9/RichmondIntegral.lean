import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Integral specializations of Richmond's second construction in §5,
scaled by three for an arbitrary target n. Allowing a rational parameter
still imposes an explicit divisibility condition on its primitive norm. -/

namespace ThreeCubesResearch.RichmondIntegral

open Polynomial SumOfThreeCubes

def normForm {R : Type*} [CommRing R] (s r : R) := s^2-s*r+r^2

/-- Write k=3n=s²r in Richmond's construction. After division of its three
coordinates by 3, x=(s+r)/3, x+y=s²r/N and z=sr(s-r)/N. -/
def OnFamily (n : ℤ) : Prop :=
  ∃ (s r : ℚ) (x y z : ℤ), s≠0 ∧ s^2*r=3*n ∧ s+r=3*x ∧
    ((x:ℚ)+y)*normForm s r=s^2*r ∧ (z:ℚ)*normForm s r=s*r*(s-r)

theorem represents {n : ℤ} (h : OnFamily n) : IsSumOfThreeCubes n := by
  obtain ⟨s,r,x,y,z,hs,hk,hx,hy,hz⟩ := h
  have hN : normForm s r ≠ 0 := by
    dsimp [normForm]; nlinarith [sq_nonneg (s-2*r),sq_pos_of_ne_zero hs]
  have ex : (x:ℚ)=(s+r)/3 := by linarith only [hx]
  have ey : (y:ℚ)=s^2*r/normForm s r-(s+r)/3 := by
    apply (eq_sub_iff_add_eq).2
    apply (eq_div_iff hN).2
    rw [← ex]; linear_combination hy
  have ez := (eq_div_iff hN).2 hz
  refine ⟨x,y,z,?_⟩
  apply (Int.cast_inj (α:=ℚ)).1
  push_cast
  rw [ex,ey,ez,show (n:ℚ)=s^2*r/3 by linarith only [hk]]
  field_simp [hN]
  unfold normForm
  ring

private theorem integral_parameter {s r : ℚ} {x n : ℤ}
    (hx : s+r=3*x) (hn : s^2*r=3*n) : ∃ u : ℤ, s=u := by
  let f : ℤ[X] := X^3 + C (-3*x)*X^2 + C (3*n)
  have hf : f.Monic := by unfold f; monicity!
  have hr : aeval s f = 0 := by
    norm_num [f]
    rw [show (aeval s) (3:ℤ[X])=(3:ℚ) by exact map_ofNat _ _]
    linear_combination s^2*hx-hn
  obtain ⟨u,he,_⟩ := exists_integer_of_is_root_of_monic hf hr
  exact ⟨u,he⟩

private theorem coprime_norm {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (normForm a b) (a^2*b) := by
  have hA : IsCoprime a (normForm a b) := by
    rw [show normForm a b=b^2+a*(a-b) by dsimp [normForm]; ring]
    exact (hab.pow_right (n:=2)).add_mul_left_right _
  have hB : IsCoprime b (normForm a b) := by
    rw [show normForm a b=a^2+b*(b-a) by dsimp [normForm]; ring]
    exact (hab.symm.pow_right (n:=2)).add_mul_left_right _
  exact hA.symm.pow_right.mul_right hB.symm

/-- This criterion covers every rational choice of the nonzero parameter. -/
theorem profile (n : ℤ) : OnFamily n ↔
    ∃ (g : ℕ) (a b : ℤ), 0 < g ∧ a≠0 ∧ IsCoprime a b ∧
    3*n=(g:ℤ)^3*a^2*b ∧ normForm a b ∣ (g:ℤ) ∧ 3 ∣ (g:ℤ)*(a+b) := by
  constructor
  · rintro ⟨s,r,x,y,z,hs,hk,hx,hy,_⟩
    obtain ⟨u,rfl⟩ := integral_parameter hx hk
    let v := 3*x-u
    have hv : r=(v:ℚ) := by dsimp [v]; push_cast; linarith only [hx]
    rw [hv] at hk hx hy
    have hu : u≠0 := by exact_mod_cast hs
    have hk' : u^2*v=3*n := by exact_mod_cast hk
    have hx' : u+v=3*x := by exact_mod_cast hx
    have hy' : (x+y)*normForm u v=u^2*v := by unfold normForm at *; exact_mod_cast hy
    have hg : 0<Int.gcd u v := by
      by_contra! h; have hd := Int.gcd_dvd_left u v
      rw [show Int.gcd u v=0 by omega] at hd; exact hu (by simpa using hd)
    obtain ⟨g,a,b,hg,hab,eu,ev⟩ := Int.exists_gcd_one' hg
    have hgyz : (g:ℤ)^2 ≠ 0 := by positivity
    have hdiv : normForm a b ∣ (g:ℤ)*(a^2*b) := by
      refine ⟨x+y,?_⟩
      apply mul_left_cancel₀ hgyz
      rw [eu,ev] at hy'
      dsimp [normForm] at *
      linear_combination -hy'
    have hab' := Int.isCoprime_iff_gcd_eq_one.2 hab
    refine ⟨g,a,b,hg,?_,hab',?_,(coprime_norm hab').dvd_of_dvd_mul_right hdiv,?_⟩
    · rintro rfl; simp [eu] at hu
    · rw [eu,ev] at hk'; linear_combination -hk'
    · refine ⟨x,?_⟩; rw [eu,ev] at hx'; linear_combination hx'
  · rintro ⟨g,a,b,hg,ha,_,hn,⟨w,hw⟩,⟨x,hx⟩⟩
    let s : ℤ := (g:ℤ)*a
    let r : ℤ := (g:ℤ)*b
    refine ⟨s,r,x,w*a^2*b-x,w*a*b*(a-b),?_,?_,?_,?_,?_⟩
    · exact_mod_cast mul_ne_zero (show (g:ℤ)≠0 by positivity) ha
    · exact_mod_cast (show s^2*r=3*n by dsimp [s,r]; linear_combination -hn)
    · exact_mod_cast (show s+r=3*x by dsimp [s,r]; linear_combination hx)
    · have h : (x+(w*a^2*b-x))*normForm s r=s^2*r := by
        dsimp [s,r,normForm]; unfold normForm at hw; rw [hw]; ring
      unfold normForm at *; exact_mod_cast h
    · have h : (w*a*b*(a-b))*normForm s r=s*r*(s-r) := by
        dsimp [s,r,normForm]; unfold normForm at hw; rw [hw]; ring
      unfold normForm at *; exact_mod_cast h

private theorem scale_small {n : ℤ} {g : ℕ}
    (hfree : ∀ p : ℕ, p.Prime → ¬(p:ℤ)^3 ∣ n) (hd : (g:ℤ)^3 ∣ 3*n) :
    g=1 ∨ g=3 := by
  have only_three (p : ℕ) (hp : p.Prime) (hpg : p ∣ g) : p=3 := by
    by_contra hp3
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    have hcop : IsCoprime (p:ℤ) 3 := by
      apply pp.coprime_iff_not_dvd.2
      intro h; have hn : p ∣ 3 := by exact_mod_cast h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hn)
    exact hfree p hp (hcop.pow_left.dvd_of_dvd_mul_left
      ((pow_dvd_pow_of_dvd (show (p:ℤ) ∣ g by exact_mod_cast hpg) 3).trans hd))
  by_cases h1 : g=1
  · exact .inl h1
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd h1
  obtain rfl := only_three p hp hpg
  obtain ⟨q,hq⟩ := hpg
  by_cases hq1 : q=1
  · right; simpa [hq1] using hq
  obtain ⟨r,hr,hrq⟩ := Nat.exists_prime_and_dvd hq1
  obtain rfl := only_three r hr (hrq.trans (hq ▸ dvd_mul_left q 3))
  obtain ⟨b,hb⟩ := hrq
  have hg9 : (9:ℤ) ∣ g := by exact_mod_cast (show 9 ∣ g from ⟨b,by rw [hq,hb]; ring⟩)
  have hh := (pow_dvd_pow_of_dvd hg9 3).trans hd
  exfalso
  apply hfree 3 Nat.prime_three
  norm_num at hh ⊢
  omega

/-- The only nonzero cube-free targets reached by the scaled construction
are the six signed values listed here. -/
theorem cubefree_iff {n : ℤ} (hn : n≠0) (hfree : ∀ p : ℕ, p.Prime → ¬(p:ℤ)^3 ∣ n) :
    OnFamily n ↔ n=9 ∨ n= -9 ∨ n=18 ∨ n= -18 ∨ n=36 ∨ n= -36 := by
  constructor
  · intro hr
    obtain ⟨g,a,b,hg,ha,_,he,hd,_⟩ := (profile n).1 hr
    have hs := scale_small hfree (show (g:ℤ)^3 ∣ 3*n from ⟨a^2*b,by rw [he]; ring⟩)
    have hN : 0 < normForm a b := by
      dsimp [normForm]; nlinarith [sq_nonneg (a-2*b),sq_pos_of_ne_zero ha]
    have hle := Int.le_of_dvd (show 0<(g:ℤ) by exact_mod_cast hg) hd
    have hgle : (g:ℤ) ≤ 3 := by rcases hs with h|h <;> norm_num [h]
    have small := hle.trans hgle
    dsimp [normForm] at small
    have ha2 : 3*a^2 ≤ 12 := by nlinarith [sq_nonneg (a-2*b)]
    have hb2 : 3*b^2 ≤ 12 := by nlinarith [sq_nonneg (b-2*a)]
    have haLo : -2 ≤ a := by nlinarith
    have haHi : a ≤ 2 := by nlinarith
    have hbLo : -2 ≤ b := by nlinarith
    have hbHi : b ≤ 2 := by nlinarith
    rcases hs with rfl|rfl <;> interval_cases a <;> interval_cases b <;>
      norm_num [normForm] at * <;> omega
  · intro h; apply (profile n).2
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨3,1,1,by decide,by decide,isCoprime_one_left,by decide,by decide,by decide⟩
    · exact ⟨3,-1,-1,by decide,by decide,isCoprime_one_left.neg_left,by decide,by decide,by decide⟩
    · exact ⟨3,1,2,by decide,by decide,isCoprime_one_left,by decide,by decide,by decide⟩
    · exact ⟨3,-1,-2,by decide,by decide,isCoprime_one_left.neg_left,by decide,by decide,by decide⟩
    · exact ⟨3,2,1,by decide,by decide,isCoprime_one_right,by decide,by decide,by decide⟩
    · exact ⟨3,-2,-1,by decide,by decide,isCoprime_one_right.neg_right,by decide,by decide,by decide⟩

end ThreeCubesResearch.RichmondIntegral
