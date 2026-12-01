import PrimeRecurrence
import MeanNewSummands

namespace A399669
open Filter Topology Finset

/-- Ordered prime pairs that have a previous even partition containing their
first summand. A partner equal to 3 is the first eligible occurrence. -/
def recurrentPairs (X : ℕ) := (countedPairs 0 1 0 0 X).filter fun z => 3<z.2

lemma recurrentPairs_iff (X p q : ℕ) : (p,q)∈recurrentPairs X ↔
    p.Prime ∧ 2<p ∧ q.Prime ∧ 3<q ∧ p+q≤2*X+2 := by
  constructor
  · intro h
    obtain ⟨hc,hq3⟩ := mem_filter.1 h
    obtain ⟨ha,_,_,_⟩ := mem_filter.1 hc
    obtain ⟨hpq,hle,hmod⟩ := mem_filter.1 ha
    obtain ⟨hP,hQ⟩ := mem_product.1 hpq
    have pp := (Nat.mem_primesLE.1 hP).2
    have pq := (Nat.mem_primesLE.1 hQ).2
    change 3<q at hq3
    have hcoe : (p+q)%2=0 := hmod
    obtain ⟨k,hk⟩ := pq.odd_of_ne_two (by omega)
    refine ⟨pp,?_,pq,hq3,hle⟩
    have := pp.two_le
    omega
  · rintro ⟨hp,h2,hq,h3,hle⟩
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨Nat.mem_primesLE.2 ⟨by omega,hp⟩,
      Nat.mem_primesLE.2 ⟨by omega,hq⟩⟩,hle,?_⟩,by dsimp;omega,by dsimp;omega,?_⟩,h3⟩
    · change (p+q)%2=0
      omega
    · intro k hk
      obtain ⟨_,_⟩ := mem_Icc.1 hk
      omega

/-- Sum of the waiting times, in index steps, over recurrent prime-summand occurrences. -/
def recurrenceMass (X : ℕ) := ∑ z∈recurrentPairs X,priorGap z.2/2

/-- Reversing the order of summation telescopes every prime's successive return times. -/
theorem twice_recurrenceMass (X : ℕ) : 2*recurrenceMass X =
    ∑ p∈(Nat.primesLE (2*X+2)).filter (fun p => 2<p),primeSpan (2*X+2-p) := by
  classical
  let N := 2*X+2
  let P := (Nat.primesLE N).filter (fun p => 2<p)
  let Q (p : ℕ) := returnPrimes (N-p)
  have hsplit :
      (∑ z∈recurrentPairs X,priorGap z.2) = ∑ p∈P,∑ q∈Q p,priorGap q := by
    apply Finset.sum_finset_product (recurrentPairs X) P Q (f:=fun z => priorGap z.2)
    rintro ⟨p,q⟩
    rw [recurrentPairs_iff]
    change _ ↔ p∈(Nat.primesLE N).filter (fun p => 2<p) ∧ q∈returnPrimes (N-p)
    rw [mem_filter,Nat.mem_primesLE,mem_return]
    dsimp [N]
    constructor
    · rintro ⟨pp,h2,pq,h3,hs⟩
      exact ⟨⟨⟨by omega,pp⟩,h2⟩,by omega,pq,h3⟩
    · rintro ⟨⟨⟨hN,pp⟩,h2⟩,hq,pq,h3⟩
      exact ⟨pp,h2,pq,h3,by omega⟩
  unfold recurrenceMass
  rw [Finset.mul_sum]
  calc
    _ = ∑ z∈recurrentPairs X,priorGap z.2 := by
      apply sum_congr rfl
      rintro ⟨p,q⟩ hz
      obtain ⟨_,_,hq,h3,_⟩ := (recurrentPairs_iff ..).1 hz
      exact priorGap_even hq h3
    _ = _ := hsplit.trans (sum_congr rfl fun p _ => sum_priorGap _)

/-- With partner q>3, the exact previous index at which p occurred is
n−priorGap(q)/2; all intermediate even partitions lack it. -/
theorem preceding_index (n p : ℕ) (hp : p∈newAcross 0 n) (hq : 3<2*n+2-p) :
    ∃ k : ℕ, k<n ∧ p∈newAcross 0 k ∧ n-k=priorGap (2*n+2-p)/2 ∧
      ∀ j : ℕ,k<j → j<n → p∉newAcross 0 j := by
  let q := 2*n+2-p
  let r := lastOddPrime (q-1)
  obtain ⟨hr,hprime,hqprime,_⟩ := mem_filter.1 hp
  have hpn : p<2*n := mem_range.1 hr
  have hq' : 3<q := hq
  have hsum : p+q=2*n+2 := by dsimp [q];omega
  have hprev : r.Prime := lastOddPrime_prime (q-1)
  have hr3 : 3≤r := le_max_left ..
  have hrq : r<q := by have := lastOddPrime_bound (q-1);dsimp [r];omega
  have he := priorGap_even (q:=q) hqprime hq'
  have hd : priorGap q=q-r := rfl
  let k := n-priorGap q/2
  have hsk : 2*k+2=p+r := by dsimp [k];omega
  have hkn : k<n := by dsimp [k];omega
  refine ⟨k,hkn,mem_filter.2 ⟨mem_range.2 (show p<2*k by omega),hprime,
    by rwa [show 2*k+2-p=r by omega],by simp⟩,by change n-k=priorGap q/2;dsimp [k];omega,?_⟩
  intro j hkj hjn ht
  have hjp := (mem_filter.1 ht).2.2.1
  have hle : 2*j+2-p≤q-1 := by omega
  have hl : 2*j+2-p≤r := le_lastOddPrime hjp hle
  omega

end A399669
#print axioms A399669.twice_recurrenceMass
#print axioms A399669.preceding_index
