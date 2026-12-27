import Dec26RSSqrtThree

/-! Cube extraction for elements with scalar nonzero reduction modulo 3. -/
namespace ThreeCubesResearch.RaySufficiency.SqrtThree

open Zsqrtd

local instance : Nonsquare 3 := by
  refine ⟨fun n h => ?_⟩
  by_cases hn : n ≤ 1
  · interval_cases n <;> contradiction
  · nlinarith

local instance : IsDomain R :=
  show IsDomain (Zsqrtd ((3:ℕ):ℤ)) from inferInstance

theorem norm_of_unit {u : R} (hu : IsUnit u) : u.norm=1 := by
  have h := norm_eq_one_iff.mpr hu
  by_contra hn
  have hm : u.norm= -1 := by omega
  have hc := congrArg (fun n : ℤ => (n:ZMod 3)) hm
  rw [norm_def] at hc
  push_cast at hc
  rw [show (3:ZMod 3)=0 by decide, zero_mul, zero_mul, sub_zero] at hc
  exact (by decide : ∀ x : ZMod 3, x*x≠ -1) _ hc

def plus : R := ⟨2,1⟩
def minus : R := ⟨2,-1⟩

theorem plus_minus : plus*minus=1 := by decide
theorem minus_plus : minus*plus=1 := by rw [mul_comm,plus_minus]

theorem shrink {a b : ℤ} (h : a*a-3*b*b=1) (hb : b≠0) (h3 : 3∣b) :
    (26*b-15*a)^2 < b^2 ∨ (26*b+15*a)^2 < b^2 := by
  have h9 : 9 ≤ b^2 := by
    obtain ⟨k,hk⟩ := h3
    have hk0 : k≠0 := by intro he;rw [hk,he] at hb;contradiction
    rw [hk]
    nlinarith [sq_pos_of_ne_zero hk0]
  have ht : ((26*b-15*a)^2-b^2)*((26*b+15*a)^2-b^2)<0 := by
    have he : ((26*b-15*a)^2-b^2)*((26*b+15*a)^2-b^2)=
        (625*b^2-225*a^2)*(729*b^2-225*a^2) := by ring
    rw [he]
    exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  by_contra! hn
  exact ht.not_ge (mul_nonneg (sub_nonneg.mpr hn.1) (sub_nonneg.mpr hn.2))

theorem shrink_unit (u : R) (hu : IsUnit u) (h3 : 3∣u.im) (h : u.im≠0) :
    ∃ w v : R, w*v=1 ∧ (u*w^3).im^2 < u.im^2 ∧ 3∣(u*w^3).im := by
  have hn := norm_of_unit hu
  rw [norm_def] at hn
  rcases shrink hn h h3 with hm|hp
  · have he : (u*minus^3).im=26*u.im-15*u.re := by
      rw [show minus^3=(⟨26,-15⟩:R) by decide,im_mul]
      change u.re*(-15)+u.im*26=_
      ring
    refine ⟨minus,plus,minus_plus,by rw [he];exact hm,?_⟩
    rw [he]
    omega
  · have he : (u*plus^3).im=26*u.im+15*u.re := by
      rw [show plus^3=(⟨26,15⟩:R) by decide,im_mul]
      change u.re*15+u.im*26=_
      ring
    refine ⟨plus,minus,plus_minus,by rw [he];exact hp,?_⟩
    rw [he]
    omega

theorem unit_cube (u : R) (hu : IsUnit u) (h3 : 3∣u.im) :
    ∃ w : R, u=w^3 := by
  by_cases h : u.im=0
  · have hn := norm_of_unit hu
    rw [norm_def,h] at hn
    have he : u.re*u.re=1 := by linarith
    have he' : u*u=1 := by
      ext <;> simp [re_mul,im_mul,h,he]
    exact ⟨u,by rw [pow_succ,sq,he',one_mul]⟩
  obtain ⟨v,w,hvw,hs,hv⟩ := shrink_unit u hu h3 h
  have hvu : IsUnit v := ⟨⟨v,w,hvw,(mul_comm w v).trans hvw⟩,rfl⟩
  have hup := hu.mul (hvu.pow 3)
  have hd : ((u*v^3).im^2).toNat < (u.im^2).toNat := by
    have hnn := sq_nonneg (u*v^3).im
    omega
  obtain ⟨r,hr⟩ := unit_cube (u*v^3) hup hv
  refine ⟨r*w,?_⟩
  rw [mul_pow,←hr,mul_assoc,←mul_pow,hvw,one_pow,mul_one]
termination_by (u.im^2).toNat
decreasing_by exact hd

theorem unit_part {u z x : R} (hu : IsUnit u) (he : x=u*z^3)
    (h : 3∣x.im) (hne : ¬3∣x.re) : 3∣u.im := by
  have hn := norm_of_unit hu
  rw [norm_def] at hn
  have ht : u.im*x.re-u.re*x.im= -3*z.im*(z.re^2+z.im^2) := by
    rw [he]
    simp only [pow_succ,pow_zero,one_mul,re_mul,im_mul]
    linear_combination -3*z.im*(z.re^2+z.im^2)*hn
  apply (Int.prime_three.dvd_mul.mp (show 3∣u.im*x.re from ?_)).resolve_right hne
  obtain ⟨w,hw⟩ := h
  refine ⟨-z.im*(z.re^2+z.im^2)+u.re*w,?_⟩
  linear_combination ht+u.re*hw

theorem primary_cube {x : R} {c : ℤ} (cp : IsCoprime x (star x))
    (h : x.norm=c^3) (hi : 3∣x.im) (hr : ¬3∣x.re) :
    ∃ w : R, x=w^3 := by
  have hx : x≠0 := by intro e;rw [e,re_zero] at hr;exact hr (dvd_zero _)
  have hs : star x≠0 := by simpa using hx
  have hh : x*star x=(c:R)^3 := by rw [←norm_eq_mul_conj,h,Int.cast_pow]
  obtain ⟨g,dy,dz,hb⟩ := bezout (star x) c
  obtain ⟨u,z,he,hu⟩ := cube_factor hx hs cp hh dy dz hb
  obtain ⟨v,hv⟩ := unit_cube u hu (unit_part hu he hi hr)
  exact ⟨v*z,by rw [he,hv,mul_pow]⟩

#print axioms unit_cube
#print axioms primary_cube

end ThreeCubesResearch.RaySufficiency.SqrtThree
