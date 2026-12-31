import Dec30HABandTest
import Dec30HATorusApprox

/-! A common scale for the good part of the moduli and all their projected readings. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}


structure Stage (M N R u h : ℕ) (w : ℤ) : Prop where
  first : 1 ≤ u
  room : 24*u ≤ R
  low : N^(R-24*u) ≤ h
  high : h ≤ N^(R-24*u+1)
  cop : M.Coprime h
  nz : w ≠ 0
  factor : |w| ≤ (N:ℤ)^(2*u-1)

theorem Stage.pos (v : Stage M N R u h w) (r : 0 < N) : 0 < h :=
  (Nat.pow_pos r).trans_le v.low

theorem Stage.short (v : Stage M N R u h w) (r : 0 < N) :
    |w| *h*((N^R:ℕ):ℤ) ≤ ((N^(2*R-20*u):ℕ):ℤ) := by
  have a := v.room
  have b := v.first
  have g : (h:ℤ) ≤ (N:ℤ)^(R-24*u+1) := by exact_mod_cast v.high
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul v.factor g (by positivity) (by positivity))
    (Int.natCast_nonneg (N^R))).trans
  push_cast
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by omega) (by omega)

theorem Stage.small (v : Stage M N R u h w) (r : 2 ≤ N) (l : Fin 3)
    (cap : fee D A l < (N:ℤ)) :
    |w| * |Block.coeff A l|^2 < ((N^R:ℕ):ℤ) := by
  have a := v.room
  have b := v.first
  have g := ((cost_ge A l).2.2.2.trans (cost_le_fee D A l)).trans_lt cap
  apply (mul_le_mul v.factor (pow_le_pow_left₀ (abs_nonneg _) g.le 2)
    (by positivity) (by positivity)).trans_lt
  rw [←pow_add,Nat.cast_pow]
  exact pow_lt_pow_right₀ (by omega) (by omega)

theorem Stage.label (v : Stage M N R u h w) (r : 2 ≤ N) (a : Center n D A M p l T)
    (nc : ∀ z : ℤ, z^3 ≠ n) (cap : fee D A l < (N:ℤ))
    (dv : p ∣ M) (e : N=p^k)
    (m : Mark n D A (T (N^R*N^R)) l (N^R) x y z)
    (g : (N:ℤ)^(2*R) ∣ t-w*h*z) (s : |t| ≤ (N:ℤ)^(2*R-20*u-1)) :
    ∃ F, Label n (fee D A l) M (N^R) (N^(2*R-20*u)) h T F := by
  have co : h.Coprime (N^R*N^R) := by
    rw [e]
    have y := Nat.Coprime.of_dvd_right dv v.cop.symm
    exact ((y.pow_right k).pow_right R).mul_right ((y.pow_right k).pow_right R)
  have w' : ((N^R*N^R:ℕ):ℤ) ∣ t-w*h*z := by
    rw [Nat.cast_mul,Nat.cast_pow,←sq,←pow_mul,mul_comm R]
    exact g
  have j : |t| ≤ ((N^(2*R-20*u):ℕ):ℤ) := by
    rw [Nat.cast_pow]
    exact s.trans (pow_le_pow_right₀ (by omega) (Nat.sub_le ..))
  have np : 0 < N := by omega
  let f := form A l x y w h t
  exact ⟨_,evaluate a (Nat.pow_pos np) (v.pos np) v.cop f
    (m.active co v.nz (coeff_ne nc a.nz a.level l) (v.small r l cap) t)
    (fun _ b d => m.transfer w' b d co) (m.bound j (v.short np))⟩

#print axioms Stage.label


end Band

end
end ThreeCubesResearch.HA
