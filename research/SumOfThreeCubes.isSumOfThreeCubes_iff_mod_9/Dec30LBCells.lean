import Dec30LBAnywhere

/-! Long collinear lists indexed by successive multiples of a base modulus. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {n : ℤ} {T : ℕ → Vec}
open DyadicCount RootBarrier

open QC SumOfThreeCubes
attribute [local instance] Rotor.threeSize

theorem multiple_cell (row : Row n T) (qp : 0 < q)
    (h : sz (T (q*d))^3 ≤ (C:ℤ)*(↑(q*d:ℕ):ℤ)^4)
    (dp : 0 < d) (l : d ≤ H) :
    Ball n (C*H^4) q (T q) (T (q*d)) := by
  have e := row.precise (q*d) (Nat.mul_pos qp dp)
  have m := Int.natCast_dvd_natCast.mpr (dvd_mul_right q d)
  refine ⟨row.compatible _ _ qp (Nat.mul_pos qp dp) (dvd_mul_right ..),
    dvd_trans (pow_dvd_pow_of_dvd m 2) e,h.trans ?_⟩
  push_cast
  rw [mul_pow,←mul_assoc,mul_right_comm (C:ℤ)]
  gcongr

def Collinear (T : ℕ → Vec) (q H : ℕ) : Prop :=
  ∀ d b : ℕ, 0 < d → d ≤ H → 0 < b → b ≤ H →
    cross (T (q*d)-T q) (T (q*b)-T q) = 0

theorem cells (plan : Planar) (space : Spatial)
    (row : Row n T) (slow : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (m : 0 < M) (w : 0 < H) (k : ℕ) :
    ∃ q : ℕ, k < q ∧ q.Coprime M ∧ Collinear T q H := by
  obtain ⟨a,N,r⟩ := slow
  let B := a.natAbs+1
  have u : 0 < B*H^4 := Nat.mul_pos (Nat.succ_pos _) (pow_pos w _)
  obtain ⟨q,y,t,z⟩ := thin_anywhere plan space row ⟨a,N,r⟩ no m u (max k N)
  have l := lt_of_le_of_lt (le_max_right k N) y
  have p : 0 < q := Nat.zero_lt_of_lt l
  have g (d : ℕ) (e : 0 < d) (v : d ≤ H) :
      Ball n (B*H^4) q (T q) (T (q*d)) := by
    apply multiple_cell row p _ e v
    exact (r _ (l.trans_le (Nat.le_mul_of_pos_right _ e))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B];omega : a ≤ (B:ℤ)) (by positivity))
  have x : Ball n (B*H^4) q (T q) (T q) := by
    simpa only [mul_one] using g 1 (by decide) w
  exact ⟨q,lt_of_le_of_lt (le_max_left k N) y,t,
    fun d b i j a c => z _ _ _ x (g d i j) (g b a c)⟩

#print axioms cells

end
end ThreeCubesResearch.LB
