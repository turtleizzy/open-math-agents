import Mathlib
import InertResidualFactors

/-! Rational cube classes on a family of Hesse curves. -/

namespace ThreeCubesResearch.IDWeight

open Polynomial InertResidualFactors

private theorem monic {X Z k : ℤ} {t : ℚ}
    (h : t^3=X*(Z-X+k*t)*Z) : ∃ P : ℤ, (P:ℚ)=t := by
  have ht : IsIntegral ℤ t := by
    let f : Cubic ℤ := ⟨1,0,-X*k*Z,-X*(Z-X)*Z⟩
    refine ⟨f.toPoly,Cubic.monic_of_a_eq_one (by rfl),?_⟩
    simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    linear_combination h
  exact IsIntegrallyClosed.isIntegral_iff.mp ht

private theorem pairwise {X Y Z P k : ℤ} (hc : IsCoprime X Z) (hx : X ≠ 0)
    (hz : Z ≠ 0) (hy : X+Y=Z+k*P) (hp : X*Y*Z=P^3) :
    IsCoprime X Y ∧ IsCoprime Y Z := by
  constructor
  · apply isCoprime_of_prime_dvd (fun e => hx e.1)
    intro q hq a b
    have c : q ∣ P := hq.dvd_of_dvd_pow (n:=3)
      (hp ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a Y) Z))
    have d : q ∣ Z := by
      rw [show Z=X+Y-k*P by linear_combination -hy]
      exact dvd_sub (dvd_add a b) (dvd_mul_of_dvd_right c k)
    exact hq.not_isUnit (hc.isUnit_of_dvd' a d)
  · apply isCoprime_of_prime_dvd (fun e => hz e.2)
    intro q hq a b
    have c : q ∣ P := hq.dvd_of_dvd_pow (n:=3)
      (hp ▸ (dvd_mul_of_dvd_right b (X*Y)))
    have d : q ∣ X := by
      rw [show X=Z+k*P-Y by linear_combination hy]
      exact dvd_sub (dvd_add b (dvd_mul_of_dvd_right c k)) a
    exact hq.not_isUnit (hc.isUnit_of_dvd' d b)

theorem cube_classes {x y p : ℚ} {k : ℤ} (hs : x+y=1+k*p) (hp : x*y=p^3) :
    ∃ a b : ℚ, x=a^3 ∧ y=b^3 ∧ p=a*b := by
  by_cases h0 : x=0
  · have e : p=0 := by simpa [h0] using hp.symm
    exact ⟨0,1,by simpa using h0,by simpa [h0,e] using hs,by simpa using e⟩
  let X := x.num
  let Z : ℤ := x.den
  have hz : Z ≠ 0 := by dsimp [Z]; exact_mod_cast x.den_ne_zero
  have hq : (Z:ℚ) ≠ 0 := by exact_mod_cast hz
  have hx : (X:ℚ)=x*Z := by dsimp [X,Z]; push_cast; exact x.mul_den_eq_num.symm
  have hx0 : X ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hx
    exact mul_ne_zero h0 hq hx.symm
  have h := monic (X:=X) (Z:=Z) (k:=k) (t:=p*Z) (by
    rw [hx]
    linear_combination (x*(Z:ℚ)^3)*hs - (Z:ℚ)^3*hp)
  obtain ⟨P,he⟩ := h
  let Y := Z-X+k*P
  have hy : (Y:ℚ)=y*Z := by
    dsimp [Y]; push_cast; rw [hx,he]
    linear_combination -(Z:ℚ)*hs
  have hf : X*Y*Z=P^3 := by
    have hf' : (X:ℚ)*Y*Z=(P:ℚ)^3 := by
      rw [hx,hy,he]
      linear_combination (Z:ℚ)^3*hp
    exact_mod_cast hf'
  have hc : IsCoprime X Z := x.isCoprime_num_den
  obtain ⟨hc1,hc2⟩ := pairwise (k:=k) hc hx0 hz (by dsimp [Y]; ring) hf
  obtain ⟨r,s,t,hr,hs',ht,ht'⟩ := three_factors (k:=1) one_ne_zero
    hc1 hc hc2 (one_dvd Z) (by simpa using hf)
  rw [one_mul] at ht
  refine ⟨(r:ℚ)/t,(s:ℚ)/t,?_,?_,?_⟩
  · apply mul_right_cancel₀ hq
    rw [← hx,hr,ht]; push_cast
    have tt : (t:ℚ) ≠ 0 := by exact_mod_cast (fun h : t=0 => hz (by simp [ht,h]))
    field_simp
  · apply mul_right_cancel₀ hq
    rw [← hy,hs',ht]; push_cast
    have tt : (t:ℚ) ≠ 0 := by exact_mod_cast (fun h : t=0 => hz (by simp [ht,h]))
    field_simp
  · apply mul_right_cancel₀ hq
    rw [← he,ht',ht]; push_cast
    have tt : (t:ℚ) ≠ 0 := by exact_mod_cast (fun h : t=0 => hz (by simp [ht,h]))
    field_simp

#print axioms cube_classes

end ThreeCubesResearch.IDWeight
