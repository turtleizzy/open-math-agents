import Dec30LCFinite
import Dec30SCritActive

/-! Choosing one translate that works simultaneously across a prescribed finite sample. -/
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

theorem choose_corner (f : ℕ → ℕ) (ne : P.Nonempty)
    (h : (A₀ ×ˢ P).card * S.powerset.card ≤
      4*tally (A₀ ×ˢ P) S (extra base) f) :
    ∃ p ∈ P, ∃ I ⊆ S, A₀.card ≤ 4 * ∑ x ∈ A₀, f (modAt (base x*p) I) := by
  by_contra! bad
  apply (not_lt_of_ge h)
  unfold tally total
  rw [sum_product,card_product,mul_assoc]
  have k : (∑ x ∈ A₀, ∑ p ∈ P, ∑ I ∈ S.powerset, f (modAt (extra base (x,p)) I)) =
      ∑ p ∈ P, ∑ I ∈ S.powerset, ∑ x ∈ A₀, f (modAt (base x*p) I) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [k]
  have r : A₀.card*(P.card*S.powerset.card) = ∑ _p ∈ P, ∑ _I ∈ S.powerset, A₀.card :=
    by simp; ring
  rw [r,mul_sum]
  refine sum_lt_sum_of_nonempty ne fun p i => ?_
  rw [mul_sum]
  exact sum_lt_sum_of_nonempty ⟨∅,mem_powerset.mpr (empty_subset S)⟩ fun I j => bad p i I (mem_powerset.mp j)

theorem extra_power (hp : p.Prime) (big : p ≤ 2^b) :
    ∃ d, QC.Band.Supported {p} d ∧ 2^(660*b) ≤ d ∧ d ≤ 2^(661*b) ∧
      ∀ K, p.Coprime K → d.Coprime K := by
  let t := Nat.log p (2^(660*b))
  refine ⟨p^(t+1),⟨pow_pos hp.pos _,?_⟩,(Nat.lt_pow_succ_log_self hp.one_lt _).le,?_,?_⟩
  · intro y hy h
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hy hp).mp (hy.dvd_of_dvd_pow h))
  · rw [pow_succ,show 661*b=660*b+b by omega,pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) big
  exact fun _ k => k.pow_left _

#print axioms choose_corner
#print axioms extra_power

end
end ThreeCubesResearch.LC
