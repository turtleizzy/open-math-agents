import Dec29AGIQuadratic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Int

/-! Inversion of the degree-three section and its obstruction at three. -/
namespace ThreeCubesResearch.AGI.Quadratic

def Xi {K : Type*} [CommRing K] (r u d : K) :=
  (d-2*u-1)*r-2*d-2*u^2

theorem inverse_identity {K : Type*} [CommRing K] (r u d : K) :
    Xi r u d^3 - 3*(1+4*u^3+3*d^2)*(1+u)*Xi r u d -
      (1+4*u^3+3*d^2)*(6*d*u+3*d+4*u^3+1) =
      (d-2*u-1)^2*(d*G r u - Jac r u) := by
  unfold Xi G L Jac
  ring

theorem inverse {r u d s n x y z : ℚ} (he : d*G r u=Jac r u)
    (hx : x=s*(1+d)/2) (hy : y=s*(1-d)/2) (hz : z=s*u)
    (hn : n=x^3+y^3+z^3) :
    ∃ w : ℚ, w^3-3*n*(x+y+z)*w=n*(2*n+3*(x-y)*(x+y)*(y+z)) := by
  refine ⟨s^2*Xi r u d/2,?_⟩
  rw [hn,hx,hy,hz]
  have hm := inverse_identity r u d
  rw [he,sub_self,mul_zero] at hm
  linear_combination s^6/8*hm

theorem monic {w : ℚ} {a b : ℤ} (h : w^3-a*w=b) :
    ∃ k : ℤ, w=(k:ℚ) := by
  have he : w.num^3=(w.den:ℤ)*(a*w.num*w.den+b*(w.den:ℤ)^2) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←w.mul_den_eq_num]
    linear_combination (w.den:ℚ)^3*h
  have hu : IsUnit (w.den:ℤ) :=
    w.isCoprime_num_den.symm.pow_right.isUnit_of_dvd ⟨_,he⟩
  have hu' : w.den=1 := by
    rcases Int.isUnit_iff.mp hu with h'|h' <;> omega
  refine ⟨w.num,?_⟩
  have e := w.mul_den_eq_num
  simpa [hu'] using e

theorem trit (x : ℤ) : ∃ r : ℤ, -1 ≤ r ∧ r ≤ 1 ∧ 3∣x-r ∧ 9∣x^3-r := by
  obtain ⟨r,hr,hd⟩ : ∃ r : ℤ, (r= -1 ∨ r=0 ∨ r=1) ∧ 3∣x-r := by
    by_cases h₁ : 3∣x-1
    · exact ⟨1,by simp,h₁⟩
    by_cases h₀ : 3∣x
    · exact ⟨0,by simp,by simpa using h₀⟩
    exact ⟨-1,by simp,by omega⟩
  refine ⟨r,by omega,by omega,hd,?_⟩
  obtain ⟨c,hc⟩ := hd
  have ex : x=r+3*c := by omega
  have er : r^3=r := by rcases hr with h | h | h <;> rw [h] <;> norm_num
  refine ⟨r^2*c+3*r*c^2+3*c^3,?_⟩
  rw [ex]
  linear_combination er

theorem hard {x y z n : ℤ} (hn : n=x^3+y^3+z^3) (h₃ : 3∣n) (h₉ : ¬9∣n)
    (h : ∃ w : ℚ, w^3-3*(n:ℚ)*(x+y+z)*w=
      n*(2*(n:ℚ)+3*(x-y)*(x+y)*(y+z))) : False := by
  obtain ⟨w,he⟩ := h
  obtain ⟨k,hk⟩ := monic (a:=3*n*(x+y+z)) (b:=n*(2*n+3*(x-y)*(x+y)*(y+z)))
      (w:=w) (by push_cast; exact he)
  rw [hk] at he
  have e : k^3-3*n*(x+y+z)*k=n*(2*n+3*(x-y)*(x+y)*(y+z)) := by
    exact_mod_cast he
  have ds : 3∣x-y := by
    obtain ⟨a,ha⟩:=trit x
    obtain ⟨b,hb⟩:=trit y
    obtain ⟨c,hc⟩:=trit z
    have hc₁ : 9∣n-(a+b+c) := by omega
    have hc₂ : 3∣a+b+c := by omega
    have hc₃ : a+b+c ≠ 0 := by omega
    have hc₄ : a+b+c = 3 ∨ a+b+c = -3 := by omega
    have hab : a=b := by omega
    omega
  obtain ⟨m,hm⟩:=h₃
  rw [hm] at e
  have hpow : 3∣k^3 := by
    refine ⟨3*m*(x+y+z)*k+m*(2*(3*m)+3*(x-y)*(x+y)*(y+z)),?_⟩
    linear_combination e
  obtain ⟨j,hj⟩:=Int.prime_three.dvd_of_dvd_pow hpow
  obtain ⟨a,ha⟩:=ds
  rw [hj,ha] at e
  have hd : 3∣2*m^2 := by
    refine ⟨j^3-m*(x+y+z)*j-m*a*(x+y)*(y+z),?_⟩
    apply mul_left_cancel₀ (by norm_num : (9:ℤ) ≠ 0)
    linear_combination -e
  have hm3 := Int.prime_three.dvd_of_dvd_pow
    ((Int.prime_three.dvd_or_dvd hd).resolve_left (by decide))
  omega

#print axioms inverse_identity
#print axioms inverse
#print axioms monic
#print axioms trit
#print axioms hard
end ThreeCubesResearch.AGI.Quadratic
