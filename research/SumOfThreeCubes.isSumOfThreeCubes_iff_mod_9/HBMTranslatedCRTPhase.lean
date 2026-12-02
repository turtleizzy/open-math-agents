import HBMTranslatedFourier
import Mathlib.Data.Int.ModEq

/-! Exact Chinese-remainder factorization of affine Fourier coefficients.
Local frequencies acquire inverse-modulus factors. -/
namespace ThreeCubesResearch.HBMTranslatedCRTPhase
open Finset ZMod AddChar HBMTranslatedFourier
open scoped ComplexConjugate

/-- If n u+m v=1, a standard character of modulus mn factors into
characters of frequencies u and v at the two local moduli. -/
theorem character {m n : ℕ} (mp : 0 < m) (np : 0<n) (u v t : ℤ)
    (bez : (n:ℤ)*u+(m:ℤ)*v=1) :
    letI : NeZero m := ⟨mp.ne'⟩
    letI : NeZero n := ⟨np.ne'⟩
    letI : NeZero (m*n) := ⟨Nat.mul_ne_zero mp.ne' np.ne'⟩
    stdAddChar (t:ZMod (m*n))=stdAddChar ((u*t:ℤ):ZMod m)*stdAddChar ((v*t:ℤ):ZMod n) := by
  let : NeZero m := ⟨mp.ne'⟩
  let : NeZero n := ⟨np.ne'⟩
  let : NeZero (m*n) := ⟨Nat.mul_ne_zero mp.ne' np.ne'⟩
  rw [stdAddChar_coe,stdAddChar_coe,stdAddChar_coe,←Complex.exp_add]
  congr 1
  have mm : (m:ℂ)≠0 := by exact_mod_cast mp.ne'
  have nn : (n:ℂ)≠0 := by exact_mod_cast np.ne'
  have be : (n:ℂ)*u+(m:ℂ)*v=1 := by exact_mod_cast bez
  push_cast
  field_simp
  linear_combination -(t:ℂ)*be

/-- Complete CRT coefficient for any Cartesian local loci, written using
integer lifts of their dot products. -/
theorem separated {m n : ℕ} (mp : 0 < m) (np : 0<n) (u v : ℤ) (bez : (n:ℤ)*u+(m:ℤ)*v=1)
    {ι κ : Type*} (S : Finset ι) (T : Finset κ) (left : ι → ℤ) (right : κ → ℤ) (z : ι → κ → ℤ)
    (lo : ∀ i∈S,∀ j∈T,z i j ≡ left i [ZMOD (m:ℤ)])
    (hi : ∀ i∈S,∀ j∈T,z i j ≡ right j [ZMOD (n:ℤ)]) :
    letI : NeZero m := ⟨mp.ne'⟩
    letI : NeZero n := ⟨np.ne'⟩
    letI : NeZero (m*n) := ⟨Nat.mul_ne_zero mp.ne' np.ne'⟩
    (∑ i ∈ S,∑ j ∈ T,stdAddChar ((z i j):ZMod (m*n)))=
      (∑ i ∈ S,stdAddChar ((u*left i:ℤ):ZMod m))*(∑ j ∈ T,stdAddChar ((v*right j:ℤ):ZMod n)) := by
  let : NeZero m := ⟨mp.ne'⟩
  let : NeZero n := ⟨np.ne'⟩
  let : NeZero (m*n) := ⟨Nat.mul_ne_zero mp.ne' np.ne'⟩
  rw [sum_mul]
  apply sum_congr rfl
  intro i hI
  rw [mul_sum]
  apply sum_congr rfl
  intro j hJ
  rw [character mp np u v _ bez]
  have e1 := (ZMod.intCast_eq_intCast_iff ..).2 ((lo i hI j hJ).mul_left u)
  have e2 := (ZMod.intCast_eq_intCast_iff ..).2 ((hi i hI j hJ).mul_left v)
  rw [e1,e2]

private noncomputable def shifted (q : ℕ) [NeZero q] : ℂ :=
  ∑ t : ZMod q,stdAddChar ((1:ZMod q)*(1*t+(-1))+(-1)*(1*t+0))

private theorem shifted_eq (q : ℕ) [NeZero q] : shifted q=(q:ℂ)*stdAddChar ((-1:ℤ):ZMod q) := by
  rw [shifted,translated_line]
  simp

/-- The unscaled product is not a valid complex equality for a shifted
line. This is the same line i−j=−1 at 5, 7 and 35. -/
theorem unscaled_fails : shifted 35≠shifted 5*shifted 7 := by
  rw [shifted_eq,shifted_eq,shifted_eq]
  have five : stdAddChar ((-1:ℤ):ZMod 5)=stdAddChar ((-7:ℤ):ZMod 35) := by
    rw [stdAddChar_coe,stdAddChar_coe];congr 1;push_cast;ring
  have seven : stdAddChar ((-1:ℤ):ZMod 7)=stdAddChar ((-5:ℤ):ZMod 35) := by
    rw [stdAddChar_coe,stdAddChar_coe];congr 1;push_cast;ring
  rw [five,seven]
  intro eq
  have together : stdAddChar ((-7:ℤ):ZMod 35)*stdAddChar ((-5:ℤ):ZMod 35)=stdAddChar ((-12:ℤ):ZMod 35) := by
    rw [←map_add_eq_mul];congr 1
  have equal : stdAddChar ((-1:ℤ):ZMod 35)=stdAddChar ((-12:ℤ):ZMod 35) := by
    rw [←together]
    push_cast at eq ⊢
    linear_combination eq/35
  have bad := injective_stdAddChar equal
  exact (by decide : ((-1:ℤ):ZMod 35)≠((-12:ℤ):ZMod 35)) bad

#print axioms character
#print axioms separated
#print axioms unscaled_fails
end ThreeCubesResearch.HBMTranslatedCRTPhase
