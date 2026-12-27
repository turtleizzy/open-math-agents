import Mathlib

/-! A local obstruction to a cubic norm condition at four admissible residue classes. -/

namespace ThreeCubesResearch.ID.Trace
open Polynomial

variable {n S u v x y z w : ℤ}

def K {R : Type*} [CommRing R] (n S u v : R) := S^3+n-3*u*v^2

def A {R : Type*} [CommRing R] (n S u v : R) :=
  n^5-3*n^2*S+K n S u v

private theorem rootIntegral {r : ℚ}
    (h : r^3 - 3*n*S*r + n*(K (n:ℚ) S u v) = 0) :
    ∃ w : ℤ, w^3-3*n*S*w+n*K n S u v=0 := by
  have hr : IsIntegral ℤ r := by
    let f : Cubic ℤ := ⟨1,0,-3*n*S,n*K n S u v⟩
    refine ⟨f.toPoly,Cubic.monic_of_a_eq_one (by rfl),?_⟩
    simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    unfold K at h ⊢
    push_cast
    linear_combination h
  obtain ⟨w,hw⟩ : ∃ w : ℤ, (w:ℚ)=r := IsIntegrallyClosed.isIntegral_iff.mp hr
  subst r
  refine ⟨w,?_⟩
  unfold K at h ⊢
  exact_mod_cast h

private theorem cancel (a b : ℤ) (ha : ¬3 ∣ a) (hab : 9 ∣ a*b) : 9 ∣ b := by
  have : 3 ∣ b := (Int.prime_three.dvd_or_dvd (show 3 ∣ a*b by omega)).resolve_left ha
  obtain ⟨c,rfl⟩ := this
  rw [show a*(3*c)=3*(a*c) by ring] at hab
  have : 3 ∣ c := (Int.prime_three.dvd_or_dvd (show 3 ∣ a*c by omega)).resolve_left ha
  omega

private theorem residue (h : x^3+y^3+z^3=n)
    (hw : w^3-3*n*(x+y+z)*w+n*K n (x+y+z) (x+y) (x+z)=0) :
    3 ∣ w-n^2 := by
  have e : (x : ZMod 3)^3+y^3+z^3=n := by exact_mod_cast congrArg (Int.cast (R:=ZMod 3)) h
  have e' : (w : ZMod 3)^3 - 3*n*(x+y+z)*w+n*K (n:ZMod 3) (x+y+z) (x+y) (x+z)=0 := by
    unfold K at hw ⊢
    have t := congrArg (Int.cast (R:=ZMod 3)) hw
    push_cast at t
    exact t
  have tab : ∀ n x y z w : ZMod 3, x^3+y^3+z^3=n →
      w^3-3*n*(x+y+z)*w+n*K n (x+y+z) (x+y) (x+z)=0 → w-n^2=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  exact tab _ _ _ _ _ e e'

theorem nine (hn : ¬9 ∣ n) (h : x^3+y^3+z^3=n)
    (hw : w^3-3*n*(x+y+z)*w+n*K n (x+y+z) (x+y) (x+z)=0) :
    9 ∣ A n (x+y+z) (x+y) (x+z) := by
  obtain ⟨k,hk⟩ := residue h hw
  have he : w=n^2+3*k := by omega
  rw [he] at hw
  have haux : n*A n (x+y+z) (x+y) (x+z) =
      9*(k*(n*(x+y+z)-n^4-3*k*n^2-3*k^2)) := by
    unfold A
    linear_combination hw
  by_cases h3 : 3 ∣ n
  · obtain ⟨m,rfl⟩ := h3
    apply cancel m _ (by omega)
    rw [show 3*m*A (3*m) (x+y+z) (x+y) (x+z)=
      3*(m*A (3*m) (x+y+z) (x+y) (x+z)) by ring] at haux
    have e : k*(3*m*(x+y+z)-(3*m)^4-3*k*(3*m)^2-3*k^2)=
        3*(k*(m*(x+y+z)-27*m^4-9*k*m^2-k^2)) := by ring
    rw [e] at haux
    omega
  · exact cancel n _ h3 ⟨_,haux⟩

set_option maxHeartbeats 2000000 in
theorem bounded (h : x^3+y^3+z^3=n)
    (hw : w^3-3*n*(x+y+z)*w+n*K n (x+y+z) (x+y) (x+z)=0) :
    n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 8 := by
  by_cases hn : 9 ∣ n
  · omega
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (nine hn h hw)
  rw [← h] at e
  unfold A K at e
  push_cast at e
  have tab : ∀ x y z : ZMod 9,
      A (x^3+y^3+z^3) (x+y+z) (x+y) (x+z)=0 →
      x^3+y^3+z^3=0 ∨ x^3+y^3+z^3=1 ∨ x^3+y^3+z^3=8 := by decide
  have eq : (n:ZMod 9)=0 ∨ (n:ZMod 9)=1 ∨ (n:ZMod 9)=8 := by
    rw [← h]
    push_cast
    exact tab _ _ _ e
  have toInt (a : ℤ) (ha : (n:ZMod 9)=a) : n % 9 = a % 9 :=
    (ZMod.intCast_eq_intCast_iff n a 9).mp ha
  rcases eq with e|e|e
  · left
    exact toInt 0 (by simpa)
  · exact Or.inr <| Or.inl <| toInt 1 (by simpa)
  · exact Or.inr <| Or.inr <| toInt 8 (by simpa)

theorem rational (h : x^3+y^3+z^3=n) (t : ℚ)
    (hw : (n:ℚ)^2*t^3-3*n*(x+y+z)*t+K (n:ℚ) (x+y+z) (x+y) (x+z)=0) :
    n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 8 := by
  obtain ⟨w,e⟩ := rootIntegral (n:=n) (S:=x+y+z) (u:=x+y) (v:=x+z) (r:=n*t) (by
    push_cast
    linear_combination (n:ℚ)*hw)
  exact bounded h e

#print axioms nine
#print axioms bounded
#print axioms rational
end ThreeCubesResearch.ID.Trace
