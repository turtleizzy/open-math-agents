import Dec27TransferBasic
import Mathlib.Data.Nat.Prime.Factorial

/-! Support conditions on the two divisors of a cubic residual. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

structure Range (b : ℤ) (P M : ℕ) : Prop where
  ne : b≠0
  level : b.natAbs≤P
  seven : 7≤P
  pos : 0<M
  ram : 27∣M
  primes : ∀ {p : ℕ}, p.Prime → ((p:ℤ)∣(M:ℤ) ↔ p≤P)

def Free (P : ℕ) (d : ℤ) := ∀ p : ℕ, p.Prime → p≤P → ¬ (p:ℤ) ∣ d

structure Good (b : ℤ) (P : ℕ) (d : ℤ) : Prop where
  pos : 0<d
  prime : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ d →
    P<p ∧ p%3=1 ∧ ¬ (p:ℤ)∣b ∧ ∃ x : ℤ, (p:ℤ) ∣ x^3-b

variable {P M p : ℕ} {b d c m : ℤ} {A B : Eis}

theorem enlarge (hb : b≠0) (N J : ℕ) (hj : 0<J) :
    ∃ P M : ℕ, N≤P ∧ J∣M ∧ Range b P M := by
  let P := N+J+b.natAbs+27
  refine ⟨P,P.factorial,by unfold P;omega,Nat.dvd_factorial hj (by unfold P;omega),
    hb,by unfold P;omega,by unfold P;omega,Nat.factorial_pos P,
    Nat.dvd_factorial (by decide) (by unfold P;omega),?_⟩
  intro p hp
  exact_mod_cast hp.dvd_factorial

theorem Range.large (r : Range b P M) (gt : P<p) : ¬(p:ℤ)∣b := by
  intro h
  have h' := Nat.le_of_dvd (Int.natAbs_pos.mpr r.ne) (Int.natCast_dvd.mp h)
  exact (not_le_of_gt gt) (h'.trans r.level)

theorem Free.congr (hd : Free P d) (r : Range b P M) (h : c ≡ d [ZMOD M]) :
    Free P c := by
  intro p hp le h0
  exact hd p hp le ((h.of_dvd ((r.primes hp).mpr le)).dvd_iff.mp h0)

theorem Free.one (P : ℕ) : Free P 1 := by
  intro p hp _ h
  have := hp.not_dvd_one
  exact this (by exact_mod_cast h)

theorem Good.free (hd : Good b P d) : Free P d :=
  fun p hp hl h => (not_lt_of_ge hl) (hd.prime p hp h).1

theorem Good.one (b : ℤ) (P : ℕ) : Good b P 1 :=
  ⟨by decide,fun p hp h => (hp.not_dvd_one (by exact_mod_cast h)).elim⟩

theorem Good.mul (hd : Good b P d) (hc : Good b P c) : Good b P (d*c) := by
  refine ⟨mul_pos hd.pos hc.pos,?_⟩
  intro p hp h
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim (hd.prime p hp) (hc.prime p hp)

theorem Good.pow (hd : Good b P d) (k : ℕ) : Good b P (d^k) := by
  induction k with
  | zero => rw [pow_zero];exact Good.one _ _
  | succ k ih => rw [pow_succ];exact ih.mul hd

theorem Good.of_dvd (hd : Good b P d) (hc : 0<c) (h : c∣d) : Good b P c :=
  ⟨hc,fun p hp hpc => hd.prime p hp (dvd_trans hpc h)⟩

theorem Rel.of_dvd (h : Rel d A B) (e : c∣d) : Rel c A B :=
  ⟨h.1.of_dvd e,h.2.of_dvd e⟩

#print axioms enlarge
#print axioms Good.mul

end ThreeCubesResearch.ResidualTransfer
