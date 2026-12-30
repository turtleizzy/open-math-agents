import Dec30LCSample

/-! Iteration through an arbitrary number of nested levels on the same finite samples. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

variable {A₀ : Finset α} {base : α → ℕ}

theorem Fits.iterate (row : Row n T) (bp : ∀ x ∈ A₀, 0 < base x) (pr : primes S)
    (p : 65536 ≤ m) (s : ∀ i < j, Supply S (m*2^i))
    (u : ∀ i < j, Light n T A₀ S base (m*2^i))
    (v : Fits n T A₀ S base (m*2^j)) :
    Fits n T A₀ S base m := by
  induction j with
  | zero => simpa using v
  | succ j ih =>
    have h : 65536 ≤ m*2^j := p.trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [pow_succ',←mul_assoc,mul_comm m 2,mul_assoc] at v
    have t := Fits.reduce row bp pr (s j (by omega)) h (u j (by omega)) v
    exact ih (fun i l => s i (by omega)) (fun i l => u i (by omega)) t

theorem Fits.half (p : 65536 ≤ m) (v : Fits n T A₀ S base m) :
    2 * tally A₀ S base (flags n T m) ≤ A₀.card*S.powerset.card :=
  (Nat.mul_le_mul_right _ (show 2 ≤ (2:ℕ)^rate m from
    le_self_pow₀ (by decide) (Nat.ne_of_gt (rate_size p).1))).trans v

#print axioms Fits.iterate
#print axioms Fits.half

end
end ThreeCubesResearch.LC
