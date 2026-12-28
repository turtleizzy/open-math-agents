import Dec28EBGridMap
import Mathlib.Algebra.Order.Ring.Abs
import Dec28EBGridSound

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {m n : ℤ}

/-- Simultaneous solvability of just the three norm relations at each
positive modulus. The sum of cubes is not imposed in this definition. -/
def Local (n m : ℤ) := ∀ D : ℕ, D≠0 → Soluble (n:ZMod D) m

private theorem shrink {m u : ℤ} {D : ℕ} (nm : m≠0)
    (h : ((m^3*u:ℤ):ZMod ((m^3).natAbs*D))=0) : ((u:ℤ):ZMod D)=0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  rw [Nat.cast_mul,Int.natCast_natAbs] at h
  have g : (m^3:ℤ)*D ∣ m^3*u := by
    apply dvd_trans _ h
    exact mul_dvd_mul (self_dvd_abs _) (dvd_refl _)
  exact (mul_dvd_mul_iff_left (pow_ne_zero 3 nm)).mp g

theorem Local.full (h : Local n m) (nm : m≠0) (D : ℕ) (d : D≠0) :
    Full (n:ZMod D) m := by
  let M := (m^3).natAbs*D
  have a : M≠0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (pow_ne_zero 3 nm)) d
  let f : ZMod M →+* ZMod D := ZMod.castHom (dvd_mul_left D (m^3).natAbs) _
  obtain ⟨A,B,x,y,z,r⟩ := h M a
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  have g := r.map f
  simp only [map_intCast] at g
  refine ⟨_,_,_,_,_,g,sub_eq_zero.mp ?_⟩
  have v := shrink (u:=i^3+j^3+k^3-n) (D:=D) nm (by simpa only [Int.cast_sub,
    Int.cast_add,Int.cast_mul,Int.cast_pow] using r.invariant)
  simpa using v

theorem Local.admissible (h : Local n m) (nm : m≠0) :
    ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  obtain ⟨_,_,x,y,z,_,e⟩ := h.full nm 9 (by decide)
  have t : ∀ i j k : ZMod 9, i^3+j^3+k^3≠4 ∧ i^3+j^3+k^3≠5 := by decide +kernel
  rw [show (9:ℤ)=((9:ℕ):ℤ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 9,
    ←ZMod.intCast_eq_intCast_iff _ _ 9,←e]
  simpa only [Int.cast_ofNat,not_or] using t x y z

#print axioms Local.full
#print axioms Local.admissible

end ThreeCubesResearch.FixedGrid
