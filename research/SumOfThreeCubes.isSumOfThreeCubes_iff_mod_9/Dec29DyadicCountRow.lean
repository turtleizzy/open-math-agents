import Dec29DyadicCountCollision
import Dec29QuadLiftMain

/-! Mixed moduli, a compatible row and the normalized dyadic displacement. -/
namespace ThreeCubesResearch.DyadicCount

open Stride
open QuadLift (Box)

structure Row (n : ℤ) (T : ℕ → Vec) : Prop where
  compatible : ∀ q r : ℕ, 0< q → 0< r → q∣r → ∀ i, (q:ℤ)∣T r i-T q i
  precise : ∀ q : ℕ, 0< q → (q:ℤ)^2∣cube (T q)-n

structure Limit (n D : ℤ) (A : Vec) (T : ℕ → Vec) : Prop where
  nz : D≠0
  level : cube A=n*D^3
  close : ∀ j : ℕ, ∀ i, (2:ℤ)^j∣A i-D*T (2^j) i

def Small (T : ℕ → Vec) (b K j : ℕ) :=
  Box (↑(2^j*b:ℕ)*(K:ℤ)) (T (2^j*b))

def Many (T : ℕ → Vec) (p : ℕ) :=
  ∀ L : ℕ, ∃ (h K J : ℕ) (S : Finset ℕ), 0< K ∧ L*p^h*K^2 < S.card ∧
    ∀ j ∈ S, J≤ j ∧ j< J+(p^h)^2 ∧ Small T (p^h) K j

variable {n D : ℤ} {T : ℕ → Vec} {A : Vec} {b i j : ℕ}

theorem Row.link (r : Row n T) (d : 0< b) (i j : ℕ) (z : Fin 3) :
    (b:ℤ)∣T (2^j*b) z-T (2^i*b) z := by
  have f (l : ℕ) := r.compatible b (2^l*b) d (by positivity) (dvd_mul_left _ _) z
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (f j) (f i)

theorem Row.depth (r : Row n T) (d : 0< b) (j : ℕ) :
    (b:ℤ)^2∣cube (T (2^j*b))-n :=
  (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left b (2^j))) 2).trans
    (r.precise _ (by positivity))

theorem Row.displacement (r : Row n T) (l : Limit n D A T) (d : 0< b) :
    ∃ W : ℕ → Vec, ∀ j, A-D • T (2^j*b)=(2:ℤ)^j • W j := by
  have c (j : ℕ) (i : Fin 3) : (2:ℤ)^j∣ A i-D*T (2^j*b) i := by
    have u : (2:ℤ)^j∣ T (2^j*b) i-T (2^j) i := by
      simpa using r.compatible (2^j) (2^j*b) (by positivity) (by positivity) (dvd_mul_right _ _) i
    rw [show A i-D*T (2^j*b) i=A i-D*T (2^j) i-D*(T (2^j*b) i-T (2^j) i) by ring]
    exact dvd_sub (l.close j i) (dvd_mul_of_dvd_right u _)
  choose W h using c
  exact ⟨W,fun j => funext (h j)⟩

#print axioms Row.link
#print axioms Row.depth
#print axioms Row.displacement

end ThreeCubesResearch.DyadicCount
