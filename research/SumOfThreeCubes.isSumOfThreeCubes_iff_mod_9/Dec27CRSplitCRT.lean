import Dec27CRSplitLocal
import Mathlib.Data.Nat.ChineseRemainder

/-! Arbitrarily large specializations obeying finitely many open conditions. -/

namespace ThreeCubesResearch.CRSplit

theorem patch (N : ℕ) (Q : ℕ → ℤ → Prop)
    (h : ∀ p : ℕ, p.Prime → p≤N → ∃ a : ℤ, ∃ k : ℕ,
      ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r) :
    ∃ x P : ℤ, 0≤x ∧ 0<P ∧ ∀ i : ℤ, ∀ p : ℕ, p.Prime → p≤N → Q p (x+P*i) := by
  let S := (Finset.range (N+1)).filter Nat.Prime
  have mem (p : ℕ) : p∈S ↔ p.Prime ∧ p≤N := by
    simp [S,and_comm]
  have h' (p : ℕ) : ∃ a : ℤ, ∃ k : ℕ, p∈S → ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r := by
    by_cases hp : p∈S
    · obtain ⟨a,k,e⟩ := h p ((mem p).mp hp).1 ((mem p).mp hp).2
      exact ⟨a,k,fun _ => e⟩
    exact ⟨0,0,fun h => (hp h).elim⟩
  choose a k he using h'
  let s (p : ℕ) := p^(k p)
  have nz (p : ℕ) (hp : p∈S) : s p≠0 := pow_ne_zero _ ((mem p).mp hp).1.ne_zero
  have cp : Set.Pairwise (S:Set ℕ) (fun i j => (s i).Coprime (s j)) :=
    fun i hi j hj ne => Nat.coprime_pow_primes _ _ ((mem i).mp hi).1 ((mem j).mp hj).1 ne
  let v (p : ℕ) := (a p:ZMod (s p)).val
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset v s S nz cp
  let P := ∏ p ∈ S, s p
  have hp : 0<P := Finset.prod_pos (fun p h => Nat.pos_of_ne_zero (nz p h))
  refine ⟨x,P,by positivity,by exact_mod_cast hp,?_⟩
  intro i p pp hl
  have hm := (mem p).mpr ⟨pp,hl⟩
  apply he p hm
  have : NeZero (s p) := ⟨nz p hm⟩
  rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
  have hd : (P:ZMod (s p))=0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (Finset.dvd_prod_of_mem s hm)
  push_cast
  change (x:ZMod (s p))+P*i=_
  rw [hd,zero_mul,add_zero,(ZMod.natCast_eq_natCast_iff ..).mpr (hx p hm)]
  simp [v]

variable {m H K B C D t z : ℤ}

theorem val_congr {a b n : ℤ} (h : a ≡ b [ZMOD n]) :
    val D t z a ≡ val D t z b [ZMOD n] :=
  ((h.mul_left (6*t)).add_left z).add ((h.pow 2).mul_left (3*D))

theorem Chart.local_open (c : Chart m H K B C D t z) (h3 : ¬3∣m)
    {p : ℕ} (hp : p.Prime) :
    ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → ¬ (p:ℤ)∣m^2*val D t z r ^3-3 := by
  obtain ⟨a,ha⟩ := c.local_choice h3 hp
  refine ⟨a,1,?_⟩
  rw [pow_one]
  intro r hr d
  have h := (((val_congr (D:=D) (t:=t) (z:=z) hr).pow 3).mul_left (m^2)).sub_right 3
  exact ha (by simpa using dvd_add h.dvd d)

theorem Chart.grow (c : Chart m H K B C D t z) (L x P : ℤ) (hx : 0≤x) (hp : 0<P) :
    ∃ i : ℤ, L<val D t z (x+P*i) := by
  let i := (L.natAbs+z.natAbs+6*t.natAbs+1:ℕ)
  let r := x+P*(i:ℤ)
  have e : (i:ℤ) ≤ r := by
    unfold r
    nlinarith [mul_nonneg (show 0≤P-1 by omega) (Int.natCast_nonneg i)]
  have gr : 0<r ∧ L-z<r ∧ -6*t<r := by unfold i at e;omega
  have gd := c.positive
  have g : 1≤6*t+3*D*r := by
    nlinarith [mul_nonneg (show 0≤3*D-1 by omega) gr.1.le]
  refine ⟨i,?_⟩
  change L<z+6*t*r+3*D*r^2
  nlinarith [mul_nonneg (show 0≤6*t+3*D*r-1 by omega) gr.1.le]

#print axioms patch
#print axioms Chart.local_open
#print axioms Chart.grow

end ThreeCubesResearch.CRSplit
