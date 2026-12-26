import Dec26PellSextic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp

/-! Recover a rational cube root from the coefficient comparisons
even when the parameter polynomials live over a larger field. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

variable [CharZero K]

noncomputable def ratio (N L B : ℚ) := (27*N^2-8*L^3+24*L*B)/(36*(B+L^2))

theorem root_square {a d : K} {N L B : ℚ} (h : B+L^2 ≠ 0)
    (hn : (N:K)= -2*a^3) (hb : 4*(B:K)=3*(a^2-d)^2) (hl : 2*(L:K)=3*(d-3*a^2)) :
    (ratio N L B:K) = a^2 := by
  have h0 : (B:K)+(L:K)^2 ≠ 0 := by exact_mod_cast h
  unfold ratio
  push_cast
  apply (div_eq_iff (mul_ne_zero (by norm_num) h0)).mpr
  rw [hn]
  linear_combination (3*a^2-2*(L:K))*((3*a^2+2*(L:K)+3*d)*hl-3*hb)

theorem twice_cube {N : ℤ} {b : ℚ} (h : b^3=4*(N:ℚ)) : ∃ c : ℤ, N=2*c^3 := by
  have hd : b.den^3=1 := by
    have H : ((4*N:ℤ):ℚ) = 4*(N:ℚ) := by push_cast; rfl
    rw [←Rat.den_pow,h,←H,Rat.den_intCast]
  have he : b.den=1 := Nat.eq_one_of_dvd_one
    (dvd_trans (dvd_pow_self _ (by decide : 3≠0)) (dvd_of_eq hd))
  have hx : b.num^3=4*N := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [Rat.coe_int_num_of_den_eq_one he,h]
  obtain ⟨c,hc⟩ := Int.prime_two.dvd_of_dvd_pow
    (show (2:ℤ) ∣ b.num^3 from ⟨2*N,by rw [hx]; ring⟩)
  rw [hc] at hx
  exact ⟨c,by apply mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0); linear_combination -hx⟩

theorem integral_sextic {N : ℤ} {L B : ℚ} {G c : K} {w : K[X]}
    (hB : B ≠ 0) (h : B+L^2 ≠ 0)
    (hd : 0 < max u.natDegree v.natDegree) (hc : IsCoprime u v)
    (he : binary u v 6 (sextic L N B G) = C c*w^2) : ∃ b : ℤ, N=2*b^3 := by
  by_cases hN : N=0
  · exact ⟨0,by simp [hN]⟩
  obtain ⟨a,d,_,hn,hb,hl,_⟩ := sextic_obstruction (Or.inl (Rat.cast_ne_zero.mpr hB))
    (Int.cast_ne_zero.mpr hN) hd hc he
  have hh : ((N:ℚ):K)= -2*a^3 := by rwa [Rat.cast_intCast]
  have hq := root_square h hh hb hl
  have ha : a ≠ 0 := fun e => (Int.cast_ne_zero (α:=K)).mpr hN (by simp [hn,e])
  apply twice_cube (b:=(N:ℚ)/ratio N L B)
  apply Rat.cast_injective (α:=K)
  rw [Rat.cast_pow,Rat.cast_div,hq,hh,Rat.cast_mul,hh]
  push_cast
  field_simp
  ring

theorem sextic_phase {N : ℤ} {L B : ℚ} {G c : K} {w : K[X]}
    (hN : N ≠ 0) (hB : B ≠ 0) (h : B+L^2 ≠ 0)
    (hd : 0 < max u.natDegree v.natDegree) (hc : IsCoprime u v)
    (he : binary u v 6 (sextic L N B G) = C c*w^2) : ∃ r : ℚ, 3*B=r^2 := by
  obtain ⟨a,d,_,hn,hb,hl,_⟩ := sextic_obstruction (Or.inl (Rat.cast_ne_zero.mpr hB))
    (Int.cast_ne_zero.mpr hN) hd hc he
  have hh : ((N:ℚ):K)= -2*a^3 := by rwa [Rat.cast_intCast]
  have hq := root_square h hh hb hl
  refine ⟨3*ratio N L B+L,Rat.cast_injective (α:=K) ?_⟩
  rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_mul,hq]
  push_cast
  apply mul_left_cancel₀ (by norm_num : (4:K) ≠ 0)
  linear_combination 3*hb-(3*a^2+2*(L:K)+3*d)*hl

#print axioms integral_sextic
#print axioms sextic_phase

end ThreeCubesResearch.PellReturn
