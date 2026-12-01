import PreviousPartitions
import ShiftedPrimeTheorem

namespace A399669
open Filter Topology

/-- All ordered prime pairs under the actual cutoff whose even sum gives the chosen index class. -/
def progressionPairs (m a X : ℕ) :=
  (((Nat.primesLE (2*X+2)).product (Nat.primesLE (2*X+2))).filter fun z =>
    z.1+z.2 ≤ 2*X+2 ∧ z.1+z.2 ≡ 2*a+2 [MOD 2*m])

def countedPairs (L m a B X : ℕ) := (progressionPairs m a X).filter fun z =>
  2 < z.2 ∧ 2*B+2 < z.1+z.2 ∧ ∀ j∈Finset.Icc 1 L, ¬(z.2-2*j).Prime

/-- The map sends an index n and a counted prime p to the ordered pair
(p,2n+2−p). Its inverse recovers n from the even sum. -/
theorem previousMass_eq_pairs (L m a B X : ℕ) :
    previousMass L m a B X = (countedPairs L m a B X).card := by
  classical
  let I := (Finset.range (X+1)).filter fun n => B<n ∧ n ≡ a [MOD m]
  change (∑ n∈I,(newAcross L n).card) = _
  rw [←Finset.card_sigma]
  let f (x : Σ _ : ℕ, ℕ) := (x.2,2*x.1+2-x.2)
  apply Finset.card_bij (i:=fun z _ => f z)
  · rintro ⟨n,p⟩ hp
    obtain ⟨hn,hp⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hX,hB,hm⟩ := Finset.mem_filter.1 hn
    obtain ⟨hpbound,hprime,hq,hgap⟩ := Finset.mem_filter.1 hp
    have hX' := Finset.mem_range.1 hX
    have hp' := Finset.mem_range.1 hpbound
    change n<X+1 at hX'
    change p<2*n at hp'
    change B<n at hB
    let q := 2*n+2-p
    have hs : p+q=2*n+2 := by dsimp [q];omega
    change (p,q) ∈ countedPairs L m a B X
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Nat.mem_primesLE.2 ⟨by omega,hprime⟩,
      Nat.mem_primesLE.2 ⟨by omega,hq⟩⟩,by omega,hs ▸ (hm.mul_left' 2).add_right 2⟩,by omega,by omega,?_⟩
    intro j hj
    rw [show q-2*j = 2*n+2-2*j-p by omega]
    exact hgap j hj
  · rintro ⟨n,p⟩ h1 ⟨n',p'⟩ h2 hh
    have hp := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 h1).2).1
    have hp' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 h2).2).1
    have e1 : p=p' := congrArg Prod.fst hh
    have e2 : 2*n+2-p=2*n'+2-p' := congrArg Prod.snd hh
    change p<2*n at hp
    change p'<2*n' at hp'
    have en : n=n' := by omega
    subst n';subst p';rfl
  · rintro ⟨p,q⟩ hh
    obtain ⟨hall,hq,hB,hgap⟩ := Finset.mem_filter.1 hh
    obtain ⟨hprod,hX,hmod⟩ := Finset.mem_filter.1 hall
    obtain ⟨hp',hq'⟩ := Finset.mem_product.1 hprod
    have hpP := (Nat.mem_primesLE.1 hp').2
    have hqP := (Nat.mem_primesLE.1 hq').2
    let n := (p+q-2)/2
    have h2 := hmod.of_dvd (dvd_mul_right 2 m)
    change (p+q)%2=(2*a+2)%2 at h2
    have hs : 2*n+2=p+q := by dsimp [n];omega
    have hm : n ≡ a [MOD m] :=
      Nat.ModEq.mul_left_cancel' (by decide : 2≠0) ((hs ▸ hmod).add_right_cancel' 2)
    have hi : n∈I := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),by omega,hm⟩
    have hqeq : 2*n+2-p=q := by omega
    refine ⟨⟨n,p⟩,Finset.mem_sigma.2 ⟨hi,Finset.mem_filter.2 ⟨Finset.mem_range.2 (show p<2*n by omega),hpP,
      hqeq ▸ hqP,?_⟩⟩,Prod.ext rfl hqeq⟩
    intro j hj
    rw [show 2*n+2-2*j-p=q-2*j by omega]
    exact hgap j hj

/-- Only finitely small pairs, the prime 2, and partners with a previous prime
can be lost when passing from all pairs to counted new summands. -/
theorem pair_loss_bound (L m a B X : ℕ) :
    (progressionPairs m a X).card ≤ previousMass L m a B X + (2*B+3)^2 +
      (2+(badPartners L (2*X+2)).card)*(2*X+2).primeCounting := by
  classical
  let N := 2*X+2
  let A := progressionPairs m a X
  let C := countedPairs L m a B X
  let S := (Finset.range (2*B+3)).product (Finset.range (2*B+3))
  let F := (Nat.primesLE N).product (Finset.Icc 1 2 ∪ badPartners L N)
  have hsub : A ⊆ (C ∪ S) ∪ F := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨hprod,hN,hm⟩ := Finset.mem_filter.1 hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.1 hprod
    by_cases hsmall : p+q ≤ 2*B+2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega),Finset.mem_range.2 (by omega)⟩))
    by_cases hq2 : q ≤ 2
    · have hpos := (Nat.mem_primesLE.1 hq).2.pos
      exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨hp,Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨hpos,hq2⟩)⟩)
    by_cases hprev : ∀ j∈Finset.Icc 1 L,¬(q-2*j).Prime
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpq,by omega,by omega,hprev⟩))
    push Not at hprev
    obtain ⟨j,hj,hprime⟩ := hprev
    exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨hp,Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨j,hj,Finset.mem_filter.2 ⟨hq,hprime⟩⟩)⟩)
  have hF : F.card ≤ (2+(badPartners L N).card)*N.primeCounting := by
    change ((Nat.primesLE N) ×ˢ (Finset.Icc 1 2 ∪ badPartners L N)).card ≤ _
    rw [Finset.card_product,Nat.primesLE_card_eq_primeCounting,mul_comm]
    exact Nat.mul_le_mul_right _ (by simpa using Finset.card_union_le (Finset.Icc 1 2) (badPartners L N))
  have hS : S.card=(2*B+3)^2 := by simp [S,pow_two]
  have hC : C.card=previousMass L m a B X := (previousMass_eq_pairs ..).symm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (C∪S) F
  have h3 := Finset.card_union_le C S
  change A.card ≤ _ + _ + (2+(badPartners L N).card)*N.primeCounting
  omega

end A399669
#print axioms A399669.previousMass_eq_pairs
#print axioms A399669.pair_loss_bound
