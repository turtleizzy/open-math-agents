import Dec30LFFour
import Dec30LFForbidden

/-! With a fixed partition of primes any residual mark must involve large contributions from different classes. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

variable {s : ℕ}

theorem Block.pos (h : Block κ D) : 0 < D := by
  obtain ⟨_,p,_⟩ := h
  exact p

theorem Block.down (h : Block κ D) (d : B ∣ D) : Block κ B := by
  obtain ⟨i,p⟩ := h
  exact ⟨i,p.down d⟩

theorem Blocks.observation (a : Blocks n C κ T) (nz : n ≠ 0)
    (l : 0 < L) (u : B ∣ L) (v : Prim V) (t : Touch n B (T L) V)
    (d : D ∣ B) (b : Block κ D) :
    (D:ℤ)^2 ≤ loss n C*sz V^3 :=
  t.part v nz d (a.row.compatible D L b.pos l (d.trans u)) (a.bound D b)

omit [NeZero q] in
theorem Blocks.mixed (a : Blocks n C κ T) (nz : n ≠ 0) (l : 0 < L)
    (m : Mark n ((s:ℤ)^2*loss n C) L q B V z) (k : Cuts n q B V z (T L))
    (d : D ∣ B) (b : Block κ D) :
    (s:ℤ)^2*(D:ℤ)^2*q < (B:ℤ)^3 := by
  have u := a.observation nz l (m.sub.trans m.top) m.prim ((cut_iff k.1).mp k) d b
  apply lt_of_le_of_lt _ m.small
  rw [mul_assoc ((s:ℤ)^2) (loss n C)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (sq_nonneg _)) (Int.natCast_nonneg _)

theorem Blocks.faces (a : Blocks n C κ T) (nz : n ≠ 0)
    (b : Block κ D) (p : 0 < s) :
    Faces n ((s:ℤ)^2*loss n C) (D*s) (T (D*s)) := by
  have u := b.pos
  have l : 0 < D*s := by positivity
  intro q d V t
  have pq := Nat.pos_of_dvd_of_pos d l
  apply divide_all _ dvd_rfl t
  intro B e₁ W v e
  have h := e₁.trans d
  have y := Nat.pos_of_dvd_of_pos h l
  have r : B ≤ B.gcd D*s := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left D y) p)
    (Nat.dvd_gcd_mul_iff_dvd_mul.mpr h)
  have k := a.observation nz l h v e (Nat.gcd_dvd_left B D) (b.down (Nat.gcd_dvd_right B D))
  have z : (B:ℤ)^2 ≤ (s:ℤ)^2*loss n C*sz W^3 := by
    have g : (B:ℤ)^2 ≤ ((s:ℤ)*(B.gcd D:ℤ))^2 := by
      rw [mul_comm]
      exact_mod_cast Nat.pow_le_pow_left r 2
    rw [mul_pow] at g
    rw [mul_assoc ((s:ℤ)^2)]
    exact g.trans (mul_le_mul_of_nonneg_left k (sq_nonneg _))
  apply cheap pq y
  rw [pow_succ (B:ℤ) 2]
  exact mul_le_mul z (by exact_mod_cast Nat.le_of_dvd pq e₁)
    (Int.natCast_nonneg B) ((sq_nonneg _).trans z)

#print axioms Blocks.mixed
#print axioms Blocks.faces

end
end ThreeCubesResearch.LF
