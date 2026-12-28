import Dec27IDRadialOrbit

/-! A noncube prime can change its denominator exponent only once
in a chain of repeated tangents in a radial plane. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

structure Chain (n : ℤ) where
  rates : Rates
  P : ℕ → Point ℤ
  zero : On n (P 0)
  one : On n (P 1)
  tangent : mix n (P 0) (P 1)=0
  rate : Rate n (rates.m 0) (rates.l 0) (P 0) (P 1)
  link : ∀ i, ∃ k : ℤ, k≠0 ∧
    step (P i) (P (i+1)) (rates.m i) (rates.l i)=scale k (P (i+2))

variable {n : ℤ} {p : ℕ} [Fact p.Prime]

theorem Chain.data (R : Chain n) (i : ℕ) :
    On n (R.P i) ∧ On n (R.P (i+1)) ∧ mix n (R.P i) (R.P (i+1))=0 ∧
    Rate n (R.rates.m i) (R.rates.l i) (R.P i) (R.P (i+1)) := by
  induction i with
  | zero => exact ⟨R.zero,R.one,R.tangent,R.rate⟩
  | succ i ih =>
    obtain ⟨ha,hb,ht,hr⟩ := ih
    obtain ⟨k,hk,hs⟩ := R.link i
    obtain ⟨hc,ht',hr'⟩ := prim_step ha hb ht hr hk hs
    refine ⟨hb,hc,ht',?_⟩
    rw [R.rates.nm,R.rates.nl]
    unfold Rate nextM nextL
    linear_combination hr'

def Chain.ConstantAt (R : Chain n) (p i : ℕ) :=
  ∀ r : ℕ, (p:ℤ)^r∣R.P i 3 ↔ (p:ℤ)^r∣R.P (i+1) 3

theorem Chain.constant_of_unit (R : Chain n)
    (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hp : ∀ i, Primitive p (R.P i))
    (i : ℕ) (hl : ¬ (p:ℤ)∣R.rates.l i) : R.ConstantAt p i := by
  obtain ⟨ha,hb,ht,hr⟩ := R.data i
  unfold Rate at hr
  exact same_power hn hl ha hb (hp _) (hp _) (by simp [Mixed,ht])
    ⟨n*(R.rates.m i-R.rates.l i),by rw [hr];ring⟩

theorem Chain.one_change (R : Chain n)
    (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hp : ∀ i, Primitive p (R.P i))
    (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3) {i j : ℕ} (hij : i<j) :
    R.ConstantAt p i ∨ R.ConstantAt p j := by
  by_cases hi : (p:ℤ)∣R.rates.l i
  · exact .inr (R.constant_of_unit hn hp j
      (R.rates.later (Nat.prime_iff_prime_int.mp Fact.out) h2 h3 hi hij))
  · exact .inl (R.constant_of_unit hn hp i hi)

#print axioms Chain.data
#print axioms Chain.constant_of_unit
#print axioms Chain.one_change

end ThreeCubesResearch.ID.Radial
