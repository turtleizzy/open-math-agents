import Dec30NXDGapStops

/-! Admissible prime classes for the auxiliary prime. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

variable {p H : ℕ} {a m : ℤ}

theorem exists_away (hp : p.Prime) (w : 3<p) : ∃ c : ℤ, Away (p:ℤ) c := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ZMod p → ZMod p := fun x => 3*x^2
  have g : ¬ Function.Injective f := by
    intro h
    have e := h (show f 1=f (-1) by dsimp [f];ring)
    have j : (p:ℤ)∣2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 _).mp
      (by push_cast;linear_combination e)
    have u := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast j)
    omega
  by_contra! i
  apply g
  apply Finite.injective_iff_surjective.mpr
  intro t
  have k : ¬ Away (p:ℤ) t.val := i _
  unfold Away at k
  push Not at k
  obtain ⟨u,v⟩ := k
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr v
  push_cast at e
  rw [ZMod.natCast_zmod_val] at e
  exact ⟨u,(sub_eq_zero.mp e).symm⟩

def Suitable (H : ℕ) (p : ℤ) : Prop :=
  p%9=2 ∧ p%32=5 ∧ ∀ q : ℕ, q.Prime → 3<q → q≤H →
    ∃ c : ℤ, Away (q:ℤ) c ∧ 1-2*(q:ℤ)^2*c ≡ p [ZMOD (q:ℤ)^3]

def AP (H : ℕ) (a m : ℤ) : Prop :=
  0 < m ∧ IsCoprime a m ∧
  (∀ q : ℕ, q.Prime → 3<q → H<q → ¬(q:ℤ)∣m) ∧
  ∀ p : ℤ, a ≡ p [ZMOD m] → Suitable H p

theorem start : AP 0 101 288 := by
  refine ⟨by decide,Int.isCoprime_iff_nat_coprime.mpr (by decide),?_,?_⟩
  · intro q hp e _ d
    have j : q∣2^5*3^2 := by
      have k : q∣288 := by exact_mod_cast d
      exact k
    rcases hp.dvd_mul.mp j with l|l
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow l)
      omega
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow l)
    omega
  intro p c
  unfold Int.ModEq at c
  exact ⟨by omega,by omega,by intros;omega⟩

#print axioms exists_away
#print axioms start

end DGap

end ThreeCubesResearch.NX
