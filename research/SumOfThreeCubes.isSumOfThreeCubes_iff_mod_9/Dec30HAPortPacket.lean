import Dec30HAPortScale

/-! A fixed finite set of auxiliary primes works simultaneously for every permitted common multiplier. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


open Grid
variable {F : ℕ → Vec → ℤ} {R : ℕ → ℕ → Vec} {L : ℕ} {tP : Grid.Table}

def Centered (n : ℤ) (M p m : ℕ) (R : ℕ → ℕ → Vec) :=
  ∀ i < m, ∃ D A l, Center n D A M p l (R i)

theorem Centered.row (h : Centered n M p m R) (i) (u : i < m) : Row n (R i) := by
  obtain ⟨_,_,_,f⟩ := h i u
  exact f.row

theorem Centered.tests (h : Centered n M p m R) (nc : ∀ z : ℤ, z^3 ≠ n) (pr : p.Prime) :
    ∃ C : ℤ, 0 < C ∧ ∀ Q : ℕ, (∃ j : ℕ, Q=p^j) → C < (Q:ℤ) →
      ∃ F : ℕ → Vec → ℤ, ∀ i < m, Test n C M Q (R i) (F i) := by
  choose! D A l v using fun i (u : i < m) => h i u
  let f i := fee (D i) (A i) (l i)
  let C := 1+∑ i ∈ range m,f i
  have fp (i) (_ : i ∈ range m) : 0 ≤ f i := (fee_pos ..).le
  have b (i) (u : i < m) : f i ≤ C := (single_le_sum fp (mem_range.mpr u)).trans (by unfold C;omega)
  refine ⟨C,add_pos_of_pos_of_nonneg (by decide) (sum_nonneg fp),?_⟩
  rintro Q ⟨j,z⟩ s
  choose! F k using fun i (u : i < m) => (v i u).test nc pr z ((b i u).trans_lt s)
  exact ⟨F,fun i u => (k i u).weaken (b i u)⟩

def Packet (n C : ℤ) (R : ℕ → ℕ → Vec) (M p m H r : ℕ) :=
  ∀ Q : ℕ, (∃ j : ℕ, Q=p^j) → C < (Q:ℤ) →
    ∀ a S : ℕ, 0 < a → M.Coprime a → a ≤ Q → 2*S*a ≤ Q → Q ≤ S^r →
    ∃ g : ℕ, M.Coprime (a*g) ∧ 0 < a*g ∧ Q ≤ 2*H*(a*g) ∧ a*g ≤ Q ∧
      (∃ j : ℕ, g ∣ H^j) ∧ Difficult n C R m Q (a*g)

theorem Centered.packet (h : Centered n M p m R) (nc : ∀ z : ℤ, z^3 ≠ n) (pr : p.Prime)
    (mp : 0 < M) (d : 0 < m) (b : 0 < r) :
    ∃ (H : ℕ) (C : ℤ), 0 < H ∧ 0 < C ∧ Packet n C R M p m H r := by
  obtain ⟨C,c,t⟩ := h.tests nc pr
  let k := r*5-1
  have e : k+1=r*5 := by unfold k;omega
  obtain ⟨p',w⟩ := frame M mp d k
  let H := overhead (m*k) p'
  have hp : 0 < H := w.pr.overhead
  have j := penalty_ge (r:=r) c hp
  refine ⟨H,penalty C H r,hp,c.trans_le j,?_⟩
  intro Q v s a S ap ac l p q
  obtain ⟨F,u⟩ := t Q v (j.trans_lt s)
  have z := Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) (Q/a)
  rw [pow_succ] at z
  have y := (Nat.le_div_iff_mul_le ap).mpr p
  exact scaled w c h.row u e ap ac l (q.trans (Nat.pow_le_pow_left (by omega) _)) s

#print axioms Centered.packet


end Port

end
end ThreeCubesResearch.HA
