import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.LinearCombination

/-! A common modular intersection at all small moduli prevents a change between
    adjacent independent affine lines when the determinant has small height. -/

namespace ThreeCubesResearch.FX.Plane

def area (a b c d : ℤ) := a*d-b*c

def affine (a b k c d l e f m : ℤ) :=
  area a b c d*m+area c d e f*k+area e f a b*l

variable {a b c d e f k l m x y u v : ℤ} {N : ℕ}

theorem modular {q : ℤ}
    (h : q ∣ k-a*x-b*y) (j : q ∣ l-c*x-d*y) (r : q ∣ m-e*x-f*y) :
    q ∣ affine a b k c d l e f m := by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_right r (area a b c d))
    (dvd_mul_of_dvd_right h (area c d e f))) (dvd_mul_of_dvd_right j (area e f a b))
    using 1 <;> try rfl
  unfold affine area
  ring

theorem unique_middle (h : k=a*x+b*y) (j : l=c*x+d*y)
    (j' : l=c*u+d*v) (r : m=e*u+f*v)
    (hi : area a b c d ≠ 0) (hj : area c d e f ≠ 0)
    (hz : affine a b k c d l e f m = 0) : x=u ∧ y=v := by
  have he : area a b c d * (m-e*x-f*y)=0 := by
    rw [h,j] at hz
    unfold affine area at hz
    unfold area
    linear_combination hz
  have em : m-e*x-f*y=0 := (mul_eq_zero.mp he).resolve_left hi
  constructor
  · apply mul_left_cancel₀ hj
    unfold area
    linear_combination f*(j'-j)+d*em-d*r
  · apply mul_left_cancel₀ hj
    unfold area
    linear_combination -e*(j'-j)-c*em+c*r

theorem force_zero {D : ℤ}
    (ha : ∀ q : ℕ, 1 ≤ q → q ≤ N → (q:ℤ) ∣ D)
    (hs : (N+1)*D.natAbs < 2^N) : D=0 := by
  have hd : Nat.lcmUpto N ∣ D.natAbs := by
    apply Finset.lcm_dvd_iff.mpr
    intro q h
    have hq := Finset.mem_Icc.mp h
    exact Int.natCast_dvd.mp (ha q hq.1 hq.2)
  by_contra hn
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  exact hs.not_ge ((Chebyshev.two_pow_le_mul_lcmUpto N).trans (Nat.mul_le_mul_left _ hl))

theorem change_impossible
    (h : k=a*x+b*y) (j : l=c*x+d*y)
    (j' : l=c*u+d*v) (r : m=e*u+f*v)
    (hi : area a b c d ≠ 0) (hj : area c d e f ≠ 0)
    (hcrt : ∀ q : ℕ, 1 ≤ q → q ≤ N → ∃ X Y : ℤ,
      (q:ℤ) ∣ k-a*X-b*Y ∧ (q:ℤ) ∣ l-c*X-d*Y ∧ (q:ℤ) ∣ m-e*X-f*Y)
    (hs : (N+1)*(affine a b k c d l e f m).natAbs < 2^N) : x=u ∧ y=v := by
  apply unique_middle h j j' r hi hj
  apply force_zero _ hs
  intro q hq hN
  obtain ⟨X,Y,hk,hl,hm⟩ := hcrt q hq hN
  exact modular hk hl hm

#print axioms modular
#print axioms unique_middle
#print axioms force_zero
#print axioms change_impossible
end ThreeCubesResearch.FX.Plane
