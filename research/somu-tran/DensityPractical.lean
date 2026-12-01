import DensityRoots
import Practical

namespace SomuTran.Density

private lemma self_le_sigma {m : ℕ} (hm : 0 < m) : m ≤ ∑ d ∈ m.divisors,d :=
  Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.2 ⟨dvd_rfl,hm.ne'⟩)

private lemma practical_product {B : ℕ} (hB : 0 < B) (hpr : Nat.IsPractical B)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p ∧ p ≤ B) :
    Nat.IsPractical (B * ∏ p ∈ Q,p) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using hpr
  | @insert p Q hp ih =>
    have hrest (i) (hi : i∈Q) := hQ i (Finset.mem_insert_of_mem hi)
    have hprod := Finset.prod_pos fun i hi => (hrest i hi).1
    have hle : B ≤ B* ∏ i ∈ Q,i := Nat.le_mul_of_pos_right B hprod
    obtain ⟨hpos,hsmall⟩ := hQ p (by simp)
    rw [Finset.prod_insert hp,←mul_assoc,mul_right_comm B p]
    exact A373687.practical_mul (ih hrest) hpos
      (Nat.le_succ_of_le (hsmall.trans (hle.trans (self_le_sigma (Nat.mul_pos hB hprod)))))

private lemma sigma_product (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime) :
    (∑ d ∈ (∏ p ∈ Q,p).divisors,d) = ∏ p ∈ Q,(p+1) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hn ih =>
    have pp := hp p (by simp)
    have hrest (i) (hi : i∈Q) := hp i (Finset.mem_insert_of_mem hi)
    have hc : p.Coprime (∏ i ∈ Q,i) := Nat.Coprime.prod_right fun i hi =>
      pp.coprime_iff_not_dvd.2 (fun h => hn (((Nat.prime_dvd_prime_iff_eq pp (hrest i hi)).1 h) ▸ hi))
    rw [Finset.prod_insert hn,Finset.prod_insert hn,hc.sum_divisors_mul,ih hrest,
      pp.divisors]
    simp [Finset.sum_insert,pp.ne_one.symm,add_comm]

noncomputable def practicalIndices (s n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter fun k => 0 < n-ordinary s k ∧ Nat.IsPractical (n-ordinary s k)

/-- Quantitative deterministic step. Good primes no larger than the base give positive,
practical remainders for all ordinary roots at scales with a sufficiently large divisor sum. -/
theorem practical_multiplicity {s n : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (j : ℕ) (Q : Finset ℕ) (hq : ∀ p ∈ Q, Good s n p ∧ p ≤ base s j)
    (hlo : 2*s*(base s j * ∏ p ∈ Q,p)^2 < n)
    (hhi : n ≤ (base s j * ∏ p ∈ Q,p)*(base s j * ∏ p ∈ Q,(p+1))) :
    2^Q.card ≤ (practicalIndices s n).card := by
  classical
  let M := base s j * ∏ p ∈ Q,p
  have hb : 0 < base s j := by unfold base; split <;> positivity
  have hqpos := Finset.prod_pos fun p hp => (hq p hp).1.1.pos
  have hm : 0 < M := Nat.mul_pos hb hqpos
  have hbase : Nat.IsPractical (base s j) := by
    unfold base
    split
    · simpa using A373687.practical_two_pow_mul_three_pow (a:=1) (by decide) j
    · simpa using A373687.practical_dyadic (a:=j) (t:=1) (by decide) (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  have hpr := practical_product hb hbase Q fun p hp => ⟨(hq p hp).1.1.pos,(hq p hp).2⟩
  have hc : (base s j).Coprime (∏ p ∈ Q,p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨pp,h5,_⟩ := (hq p hp).1
    have c (v : ℕ) (hv : 0 < v) (hlt : v<p) : v.Coprime p :=
      (pp.coprime_iff_not_dvd.2 fun h => hlt.not_ge (Nat.le_of_dvd hv h)).symm
    unfold base
    split
    · exact (c 2 (by decide) (by omega)).mul_left ((c 3 (by decide) (by omega)).pow_left j)
    · exact (c 2 (by decide) (by omega)).pow_left j
  have hsum : base s j * ∏ p ∈ Q,(p+1) ≤ ∑ d ∈ M.divisors,d := by
    dsimp [M]
    rw [hc.sum_divisors_mul,sigma_product Q fun p hp => (hq p hp).1.1]
    exact Nat.mul_le_mul_right _ (self_le_sigma hb)
  have hh : n ≤ M*(∑ d ∈ M.divisors,d) := hhi.trans (Nat.mul_le_mul_left M hsum)
  change 2*s*M^2 < n at hlo
  apply (ordinary_root_multiplicity hs h0 h4 j Q fun p hp => (hq p hp).1).trans
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hr,hcong⟩ := Finset.mem_filter.mp hk
  have hsmall : k < 2*M := Finset.mem_range.mp hr
  have hnum : k*((s-2)*k-(s-4)) ≤ s*(2*M)^2 := by
    calc
      _ ≤ k*((s-2)*k) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ ≤ k*(s*k) := by gcongr; omega
      _ = s*k^2 := by ring
      _ ≤ _ := by gcongr
  have hor : ordinary s k ≤ 2*s*M^2 := by
    unfold ordinary
    exact Nat.div_le_of_le_mul (by nlinarith)
  have hpositive : 0 < n-ordinary s k := by omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : ordinary s k ≤ n)).1 hcong
  have ht0 : 0 < t := by cases t with | zero => simp at ht; omega | succ t => omega
  have htl : t ≤ ∑ d ∈ M.divisors,d :=
    Nat.le_of_mul_le_mul_left ((ht ▸ Nat.sub_le n (ordinary s k)).trans hh) hm
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_range.2 ?_,hpositive,?_⟩
  · have hle : 2*M ≤ 2*s*M^2 := by
      calc
        _ ≤ 2*s*(M*M) := by
          have hmul := Nat.le_mul_of_pos_right M hm
          nlinarith [Nat.mul_le_mul (by omega : 1 ≤ s) hmul]
        _ = _ := by ring
    omega
  · rw [ht]
    exact A373687.practical_mul hpr ht0 htl.step

end SomuTran.Density

#print axioms SomuTran.Density.practical_multiplicity
