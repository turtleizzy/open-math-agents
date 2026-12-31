import Dec30HABandCapture
import Dec30QCDrawLoss

/-! Any fixed number of individually subquadratic centered rows sharing a pole miss a polynomial improvement over the critical height for all but a subpower number of multipliers. -/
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

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


theorem few (E k : ℕ) (kp : 0 < k) :
    ∃ L : ℕ, ∀ N z : ℕ, L ≤ N → 0 < z → z ≤ N^E → z.divisors.card^k ≤ N := by
  let t := k*(E+1)
  have tp : 0 < t := Nat.mul_pos kp (Nat.succ_pos E)
  refine ⟨((24*t)^t)^(48^t),?_⟩
  intro N z l p s
  have y : z.divisors.card ≤ QC.Draw.loss z :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (24:ℕ)))
  have e := (Nat.pow_le_pow_left y t).trans
    ((QC.Draw.loss_power tp p).trans (Nat.mul_le_mul l s))
  rw [←pow_succ' N] at e
  unfold t at e
  rw [pow_mul] at e
  by_contra! bad
  exact e.not_gt (Nat.pow_lt_pow_left bad (by omega))

def Scarce (n : ℤ) (P : ℕ → ℕ → Vec) (m N R q k : ℕ) :=
  N^(2*R) ≤ q ∧ q ≤ N^(3*R) ∧
    ∃ S : Finset ℕ, S.card^k ≤ N ∧
      ∀ b : ℕ, 0 < b → b ≤ N → b ∉ S → ∀ i < m, ∀ X,
        Hit n (P i) (q*b) X → ((q*b:ℕ):ℤ)^(12*R+1) < sz X^(9*R)

theorem scarce (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (mp : 0 < M) (s : 0 < m) (v : ∀ i < m, Gentle n M p (P i))
    (k : ℕ) (kp : 0 < k) :
    ∃ L : ℕ, ∀ N : ℕ, (∃ j : ℕ, N=p^j) → L ≤ N →
      ∃ q, Scarce n P m N (Torus.scale m) q k := by
  obtain ⟨L,t⟩ := capture y nc pr mp s v
  obtain ⟨H,u⟩ := few (6*Torus.scale m*m+M) k kp
  refine ⟨max L H,?_⟩
  intro N e b
  obtain ⟨q,z,a,c,d,h,w⟩ := t N e ((le_max_left ..).trans b)
  refine ⟨q,a,c,z.divisors,u N z ((le_max_right ..).trans b) d h,?_⟩
  intro b p l j i g X z'
  by_contra! k
  exact j (Nat.mem_divisors.mpr ⟨w b p l i g ⟨X,z',k⟩,d.ne'⟩)

#print axioms scarce


end Band

end
end ThreeCubesResearch.HA
