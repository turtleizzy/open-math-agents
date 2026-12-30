import Dec29FXWildInitial

/-! A coefficientwise reduction and lifting the first two digits. -/
namespace ThreeCubesResearch.FX.WildTwo
open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

structure Reduction (K : Type*) [CommRing K] where
  f : K →+* R
  onto : Function.Surjective f
  ker : ∀ x, f x = 0 → (3:K) ∣ x

namespace Reduction
variable {K : Type*} [CommRing K]
variable (r : Reduction K) {U D Z N A H B W u d : K}

theorem cast_three : r.f 3 = 0 := by
  rw [map_ofNat]
  exact_mod_cast (CharP.cast_eq_zero R 3)

theorem cast_four : r.f 4 = 1 := by
  rw [show (4:K) = 3+1 by norm_num,map_add,r.cast_three,map_one,zero_add]

theorem cast_two : r.f 2 = -1 := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [←map_one r.f,←map_add,show (2:K)+1=3 by norm_num,r.cast_three]

theorem cast_nine : r.f 9 = 0 := by
  rw [show (9:K)=3^2 by norm_num,map_pow,r.cast_three,zero_pow (by decide : 2 ≠ 0)]

theorem lift_eq {x y : K} (h : r.f x = r.f y) : ∃ z, x = y+3*z := by
  obtain ⟨z,hz⟩ := r.ker (x-y) (by rw [map_sub,h,sub_self])
  exact ⟨z,sub_eq_iff_eq_add'.mp hz⟩

theorem lift_mul {x y : K} (h : r.f y ∣ r.f x) : ∃ u v, x = y*u+3*v := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨u,hu⟩ := r.onto q
  obtain ⟨v,hv⟩ := r.lift_eq (show r.f x = r.f (y*u) by rw [map_mul,hu,hq])
  exact ⟨u,v,hv⟩

variable [IsDomain K] [CharZero K]

theorem peel {x y z b : K} (hb : r.f b ≠ 0) (e : 3*x = b*y+9*z) :
    r.f b ∣ r.f x := by
  have eh := congrArg r.f e
  rw [map_mul,map_add,map_mul,map_mul,r.cast_three,r.cast_nine,zero_mul,zero_mul,add_zero] at eh
  obtain ⟨v,hv⟩ := r.ker y ((mul_eq_zero.mp eh.symm).resolve_left hb)
  have ex : x = b*v+3*z := by
    apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
    rw [hv] at e
    linear_combination e
  rw [ex,map_add,map_mul,map_mul,r.cast_three,zero_mul,add_zero]
  exact dvd_mul_right _ _

omit [IsDomain K] [CharZero K] in
theorem residue (e : 4*(U*D^2+Z^3)+27*U^3=81*N) :
    r.f U * (r.f D)^2 + (r.f Z)^3 = 0 := by
  have t := congrArg r.f e
  rw [show (27:K)=3*9 by norm_num,show (81:K)=3*27 by norm_num] at t
  simpa only [map_add,map_mul,map_pow,r.cast_three,r.cast_four,one_mul,zero_mul,add_zero] using t

theorem second (cop : IsCoprime (r.f H) (r.f A)) (ne : r.f H ≠ 0)
    (na : r.f A ≠ 0) (nb : r.f B ≠ 0) (eu : r.f U = r.f A^3*r.f B)
    (ed : r.f D = r.f H^3*r.f B) (ez : r.f Z = -r.f A*r.f H^2*r.f B)
    (e : 4*(U*D^2+Z^3)+27*U^3=81*N) :
    ∃ B' u' d' W', r.f B' = r.f B ∧
      U = A^3*B'+9*u' ∧ D = H^3*B'+9*d' ∧ Z = -A*H^2*B'+3*W' := by
  obtain ⟨u,hu⟩ := r.lift_eq (show r.f U = r.f (A^3*B) by rw [map_mul,map_pow,eu])
  obtain ⟨d,hd⟩ := r.lift_eq (show r.f D = r.f (H^3*B) by rw [map_mul,map_pow,ed])
  obtain ⟨W,hW⟩ := r.lift_eq (show r.f Z = r.f (-A*H^2*B) by rw [map_mul,map_mul,map_neg,map_pow,ez])
  have m : ∃ t, 4*B^2*H^3*(H^3*u+2*A^3*d)=3*t := by
    refine ⟨9*N - 3*U^3 - 4*(A^3*B*d^2+2*H^3*B*u*d+3*u*d^2+
      A^2*H^4*B^2*W-3*A*H^2*B*W^2+3*W^3),?_⟩
    apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
    rw [hu,hd,hW] at e
    rw [hu]
    linear_combination e
  obtain ⟨t,ht⟩ := m
  have hm := congrArg r.f ht
  simp only [map_mul,map_add,map_pow,r.cast_three,r.cast_four,r.cast_two,one_mul,neg_one_mul,
    zero_mul] at hm
  have rel : r.f H^3 * r.f u = r.f A^3 * r.f d := by
    apply eq_of_sub_eq_zero
    rw [sub_eq_add_neg,← neg_mul]
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (pow_ne_zero 2 nb) (pow_ne_zero 3 ne))
  have dv := (cop.symm.pow_left.pow_right (n:=3)).dvd_of_dvd_mul_left
    (show r.f A^3 ∣ r.f H^3 * r.f u from ⟨r.f d,rel⟩)
  obtain ⟨l,hl⟩ := dv
  obtain ⟨L,hL⟩ := r.onto l
  have he : r.f d = r.f H^3*l := by
    apply mul_left_cancel₀ (pow_ne_zero 3 na)
    rw [←rel,hl]
    ring
  obtain ⟨v,hv⟩ := r.lift_eq (show r.f u = r.f (A^3*L) by rw [map_mul,map_pow,hL,hl])
  obtain ⟨w,hw⟩ := r.lift_eq (show r.f d = r.f (H^3*L) by rw [map_mul,map_pow,hL,he])
  refine ⟨B+3*L,v,w,W+A*H^2*L,?_,?_,?_,?_⟩
  · rw [map_add,map_mul,r.cast_three,zero_mul,add_zero]
  · rw [hu,hv];ring
  · rw [hd,hw];ring
  · rw [hW];ring

#print axioms residue
#print axioms second
end Reduction
end ThreeCubesResearch.FX.WildTwo
