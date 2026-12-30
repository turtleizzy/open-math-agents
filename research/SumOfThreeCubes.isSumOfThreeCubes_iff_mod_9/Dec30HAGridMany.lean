import Dec30HAGridEscape
import Dec30HACrossing

/-! Finite recovery from m rows with the height margin supplied by arbitrarily many coprime moduli. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L M : ℕ} {x y : Point} {X Y V W : Vec} {p : Table}
variable {R : ℕ → ℕ → Vec}

open SumOfThreeCubes

theorem recover_many (rows : ∀ i < m, Row n (R i)) (h : Frame M m k p) (L : ℕ)
    (P : Vec → Prop)
    (size : ∀ X, P X → (overhead (m*k) p:ℤ)^((k+1)*2)*(3*sz X^3+|n|) <
      ((2:ℤ)^L)^((k+1)*2))
    (cover : ∀ x, Cell (k*L+1) m x → ∃ i < m, ∃ X, P X ∧ Hit n (R i) (span m k L p x x) X)
    (unique : ∀ x y, Near m x y → ∀ i < m, ∀ X Y, P X → P Y →
      Hit n (R i) (span m k L p x y) X → Hit n (R i) (span m k L p x y) Y → X=Y) :
    IsSumOfThreeCubes n := by
  by_contra no
  let Q i g X := P X ∧ Hit n (R i) g X
  have small (i) (_ : i < m) (g X) (e : Q i g X) :
      ∃ z : ℤ, z ≠ 0 ∧ (overhead (m*k) p:ℤ)^((k+1)*2)*|z| < ((2:ℤ)^L)^((k+1)*2) ∧
      ∀ b, Q i b X → (b:ℤ)^2 ∣ z := by
    refine ⟨cube X-n,fun eq => no ⟨X 0,X 1,X 2,(sub_eq_zero.mp eq).symm⟩,?_,
      fun _ v => v.2.target⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (error_upper X n) (by positivity)) (size X e.1)
  have edge (x y) (s : Near m x y) (i) (u : i < m) (X Y)
      (e : Q i (span m k L p x x) X) (f : Q i (span m k L p y y) Y) : X = Y := by
    apply unique x y s i u X Y e.1 f.1
    · exact Hit.down (rows i u) e.2 (h.pr.pos ..) (block_dvd ..)
    unfold span
    rw [block_comm]
    exact Hit.down (rows i u) f.2 (h.pr.pos ..) (block_dvd ..)
  obtain ⟨x,t,a⟩ := h.escape L 2 Q edge small
  obtain ⟨i,r,X,e⟩ := cover x t
  exact a i r X e

#print axioms recover_many

end
end ThreeCubesResearch.HA
