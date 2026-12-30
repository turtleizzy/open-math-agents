import Dec30LCZone

/-! One common translate for the entire finite list with the original signed level and no free scale loss. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

open RootBarrier
variable {c d r₀ : ℕ}

set_option exponentiation.threshold 1400100

theorem Zone.translate (row : Row n T) (no : ¬ IsSumOfThreeCubes n)
    (hm : 65536 ≤ m) (hw : 16 ≤ w)
    (few : (excluded n).card ≤ 2^(w^2)) (room : w^4 ≤ m^3)
    (x : Zone n T (m*2^j) b d) (ok : ∀ y ∈ A₀, Eligible n (base y))
    (h : ∀ y ∈ A₀, base y ≤ 2^b) :
    ∃ r, Eligible n r ∧ 2^(660*b) ≤ r ∧ r ≤ 2^(670*b) ∧
      A₀.card ≤ 4 * ∑ y ∈ A₀, away n T m (base y*r) := by
  let a := m*2^j
  let E := excluded n
  let S := bits a E
  let P := bonus a E
  have v (y) (i : y ∈ A₀) := x.regular row (ok y i)
    ((h y i).trans (Nat.pow_le_pow_right (by decide) (show b ≤ 2*b by omega)))
  have f (y) (i : y ∈ A₀) (p) (u : p ∈ P) : Reg T S E (8*a) (d*base y*p) := by
    have r : base y*p ≤ 2^(2*b) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul (h y i) (x.scale.bonus u)
    rw [mul_assoc]
    exact (x.regular row ((ok _ i).mul (eligible_bonus x.nz u)) r).1
  have c := finite_bound (base:=fun y => d*base y) (j:=j) row no hm hw few room
    rfl (fun y i => (v y i).1) f (fun y i => (v y i).2)
  have e : E.card ≤ 2^(a^3) := by
    have l : m ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
    exact few.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans
        (room.trans (Nat.pow_le_pow_left l _))))
  have ne : P.Nonempty := card_pos.mp ((show 0 < 2^rate a*2^(a^4) by positivity).trans_le
    (bonus_many x.scale.big e))
  obtain ⟨p,hp,I,i,y⟩ := choose_corner _ ne c
  have r := eligible_bonus x.nz hp
  have u : d*p ≤ 2^(663*b) := by
    apply (Nat.mul_le_mul x.high (x.scale.bonus hp)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l := x.scale.interval (x.low.trans (Nat.le_mul_of_pos_right d r.pos)) u i
  refine ⟨modAt (d*p) I,eligible_mod x.nz (x.elig.mul r) i,l.1,l.2,?_⟩
  have j (z) : modAt (d*base z*p) I = base z*modAt (d*p) I := by unfold modAt; ring
  simpa only [j] using y

#print axioms Zone.translate

end
end ThreeCubesResearch.LC
