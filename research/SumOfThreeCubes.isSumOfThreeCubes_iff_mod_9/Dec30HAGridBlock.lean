import Dec30HAGridWeight

/-! A separate prime for each Boolean corner realizes the weights up to fixed factors. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {L : ℕ} {x y : Point} {s t : Finset ℕ}

abbrev Table := Finset ℕ → ℕ
variable {p r : Table}

def Primes (m : ℕ) (p : Table) := ∀ s ∈ corners m, (p s).Prime

def power (p a : ℕ) := p^(Nat.log p (2^a))

def block (m L : ℕ) (p : Table) (x y : Point) :=
  ∏ s ∈ corners m,power (p s) (weight m L x y s)

def overhead (m : ℕ) (p : Table) := (∏ s ∈ corners m,p s) * 2^m

theorem block_comm (m L : ℕ) (p : Table) (x y : Point) :
    block m L p x y = block m L p y x := by unfold block; rw [weight_comm]

theorem block_dvd (m L : ℕ) (p : Table) (x y : Point) :
    block m L p x y ∣ block m L p x x := by
  apply prod_dvd_prod_of_dvd
  intro s _
  exact pow_dvd_pow _ (Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (weight_le ..)))

theorem block_upper (m L : ℕ) (p : Table) (x : Point) :
    block m L p x x ≤ 2^L := by
  have e : block m L p x x ≤ ∏ s ∈ corners m,2^(weight m L x x s) :=
    prod_le_prod' fun s _ => Nat.pow_log_le_self _ (by positivity)
  rw [prod_pow_eq_pow_sum,weight_self] at e
  exact e

theorem Primes.pos (v : Primes m p) (L) (x y : Point) : 0 < block m L p x y :=
  prod_pos fun s t => Nat.pow_pos (v s t).pos

theorem Primes.overhead (v : Primes m p) : 0 < overhead m p :=
  Nat.mul_pos (prod_pos fun s t => (v s t).pos) (by positivity)

theorem Primes.lower (v : Primes m p) (c : Near m x y) :
    2^L ≤ Grid.overhead m p * block m L p x y := by
  have e : (∏ s ∈ corners m,2^(weight m L x y s)) ≤
      ∏ s ∈ corners m,(p s * power (p s) (weight m L x y s)) := by
    apply prod_le_prod'
    intro s t
    unfold power
    rw [←pow_succ']
    exact (Nat.lt_pow_succ_log_self (v s t).one_lt _).le
  rw [prod_pow_eq_pow_sum,prod_mul_distrib] at e
  apply (Nat.pow_le_pow_right (by decide) c.total).trans
  rw [pow_add,Grid.overhead,mul_right_comm]
  exact Nat.mul_le_mul_right _ e

theorem Primes.opposite (a : Primes m p) (b : Primes m r)
    (u : i < m) (z : x i = 0) (g : y i = L)
    (ne : ∀ s ∈ corners m, ∀ t ∈ corners m, s ≠ t → p s ≠ r t) :
    (block m L p x x).Coprime (block m L r y y) := by
  apply Nat.Coprime.prod_left
  intro s e
  apply Nat.Coprime.prod_right
  intro t h
  unfold power
  by_cases j : s=t
  · subst t
    rcases weight_opposite u z g s with l|l <;> simp [l]
  exact ((Nat.coprime_primes (a _ e) (b _ h)).mpr (ne s e t h j)).pow _ _

#print axioms Primes.lower
#print axioms Primes.opposite

end
end ThreeCubesResearch.HA.Grid
