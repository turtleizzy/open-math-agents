import Dec30LCSparse
import Dec30LBGradient

/-! Combining new prime factors is valid even when they already divide the starting modulus. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def modAt (b : ℕ) (I : Finset ℕ) := b * ∏ p ∈ I, p

structure Hit (n : ℤ) (T : ℕ → Vec) (q : ℕ) (X : Vec) : Prop where
  residue : FX.Mesh.congr q X (T q)
  target : (q:ℤ)^2 ∣ cube X-n

def primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

theorem modAt.pos (bp : 0 < b) (u : primes I) : 0 < modAt b I :=
  Nat.mul_pos bp (prod_pos fun i v => (u i v).pos)

theorem modAt.dvd (b : ℕ) (u : I ⊆ J) : modAt b I ∣ modAt b J :=
  Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset I J id u)

theorem modAt.single (b : ℕ) (u : p ∈ I) : b*p ∣ modAt b I :=
  Nat.mul_dvd_mul_left _ (dvd_prod_of_mem id u)

theorem Hit.down (row : Row n T) (x : Hit n T q X) (p : 0 < q) (l : b ∣ q) :
    Hit n T b X := by
  have d := Int.natCast_dvd_natCast.mpr l
  refine ⟨fun i => ?_,dvd_trans (pow_dvd_pow_of_dvd d 2) x.target⟩
  have a := row.compatible b q (Nat.pos_of_dvd_of_pos l p) p l i
  simpa using dvd_add (d.trans (x.residue i)) a

theorem merge_moduli (bp : 0 < b) (pr : primes I) (o : (b:ℤ)^k ∣ z)
    (x : ∀ p ∈ I, ((↑(b*p:ℕ)):ℤ)^k ∣ z) : (modAt b I:ℤ)^k ∣ z := by
  obtain ⟨y,rfl⟩ := o
  unfold modAt
  rw [Nat.cast_mul,mul_pow,Nat.cast_prod,←prod_pow]
  apply mul_dvd_mul (dvd_refl _)
  apply Finset.prod_dvd_of_coprime
  · intro p u t v n
    have h := (Nat.coprime_primes (pr p u) (pr t v)).mpr n
    exact (show IsCoprime (p:ℤ) (t:ℤ) by simpa [Int.isCoprime_iff_nat_coprime] using h).pow
  intro p u
  have i := x p u
  rw [Nat.cast_mul,mul_pow] at i
  exact (mul_dvd_mul_iff_left (by positivity : (b:ℤ)^k ≠ 0)).mp i

#print axioms Hit.down
#print axioms merge_moduli

end
end ThreeCubesResearch.LC
