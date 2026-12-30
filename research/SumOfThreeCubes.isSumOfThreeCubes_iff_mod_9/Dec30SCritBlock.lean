import Dec30SCritRates

/-! A dyadic prime block may be used inside an arbitrary larger cube. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh Finset _root_.ThreeCubesResearch.SCrit.Count
open scoped Classical

variable {P : Vec} {m g : ℤ} {S T x y : Bits} {n : ℕ}

theorem pieces (hx : x ⊆ T \ S) (hy : y ⊆ S) :
    Disjoint x y ∧ (x ∪ y) \ S = x ∧ (x ∪ y) ∩ S = y := by
  have e : Disjoint x S := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hx hp)).2
  refine ⟨disjoint_left.mpr (fun _ hp h => disjoint_left.mp e hp (hy h)),?_,?_⟩
  · ext i
    have a : i ∈ y → i ∈ S := fun hi => hy hi
    have b : i ∈ x → i ∉ S := fun hi => disjoint_left.mp e hi
    simp only [mem_sdiff,mem_union]
    tauto
  · ext i
    have a : i ∈ y → i ∈ S := fun hi => hy hi
    have b : i ∈ x → i ∉ S := fun hi => disjoint_left.mp e hi
    simp only [mem_inter,mem_union]
    tauto

theorem count_parts (P : Vec) (m g : ℤ) (sub : S ⊆ T) :
    #(tail P m T g) = ∑ x ∈ (T \ S).powerset, #(tail P (modulus m x) S g) := by
  let A : Finset (Σ _ : Bits, Bits) :=
    (T \ S).powerset.sigma fun x => tail P (modulus m x) S g
  have h : #A = #(tail P m T g) := by
    refine card_bij' (fun p _ => p.1 ∪ p.2) (fun x _ => ⟨x \ S,x ∩ S⟩) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_sigma.mp h
      have i : x ⊆ T \ S := mem_powerset.mp hx
      obtain ⟨j,e⟩ := mem_tail.mp hy
      change x ∪ y ∈ tail P m T g
      apply mem_tail.mpr
      refine ⟨union_subset (fun _ h => (mem_sdiff.mp (i h)).1) (j.trans sub),?_⟩
      rw [modulus_up m (pieces i j).1]
      exact e
    · intro x hx
      obtain ⟨a,b⟩ := mem_tail.mp hx
      have l : x \ S ⊆ T \ S := fun p hp =>
        mem_sdiff.mpr ⟨a (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
      rw [show (⟨x \ S, x ∩ S⟩ : Σ _ : Bits, Bits) ∈ A ↔ (x \ S) ∈ (T \ S).powerset ∧ x ∩ S ∈ tail P (modulus m (x \ S)) S g from mem_sigma]
      refine ⟨mem_powerset.mpr l, mem_tail.mpr ⟨inter_subset_right,?_⟩⟩
      have r := modulus_up m (pieces l (inter_subset_right (s₁:=x) (s₂:=S))).1
      rw [sdiff_union_inter] at r
      change Large P (modulus m (x \ S) * mult (x ∩ S)) g
      rw [← r]; exact b
    · rintro ⟨x,y⟩ hx
      obtain ⟨a,b⟩ := mem_sigma.mp hx
      obtain ⟨_,l,r⟩ := pieces (mem_powerset.mp a) (mem_tail.mp b).1
      change (⟨(x ∪ y) \ S, (x ∪ y) ∩ S⟩ : Σ _ : Bits, Bits) = ⟨x,y⟩
      rw [l,r]
    · exact fun x _ => sdiff_union_inter x S
  simpa only [A,card_sigma] using h.symm

namespace Dyadic

structure Block (S : Bits) (n : ℕ) : Prop where
  count : #S = dim n
  range : ∀ p ∈ S, (2:ℤ)^(n^2) ≤ p ∧ (p:ℤ) ≤ 2^(n^2+n)

theorem Block.lo (b : Block S n) (s : x ⊆ S) : (2:ℤ)^(n^2*#x) ≤ mult x := by
  rw [pow_mul,← Finset.prod_const]
  exact prod_le_prod (fun _ _ => by positivity) (fun p hp => (b.range p (s hp)).1)

theorem Block.hi (b : Block S n) (s : x ⊆ S) : mult x ≤ (2:ℤ)^((n^2+n)*#x) := by
  rw [pow_mul,← Finset.prod_const]
  exact prod_le_prod (fun _ _ => by positivity) (fun p hp => (b.range p (s hp)).2)

theorem Block.frame (b : Block S n) (hn : 16 ≤ n)
    (hp : Primes S) (hm : 0 < m) (hu : UnitAt P (modulus m S)) :
    Frame P m S (sizes n hn) (threshold n) (threshold (n^2)) := by
  refine ⟨hm,hp,hu,by unfold threshold; positivity,?_,?_,?_⟩
  · intro x hx l
    have e := b.lo hx
    rw [l] at e
    exact (weak_weight hn).trans e
  · intro x hx l
    have e := b.lo hx
    rw [l] at e
    exact (strong_weight hn).trans
      (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (one_le_pow₀ (by decide))))
  · intro x hx l
    have e := b.hi hx
    rw [l] at e
    exact e.trans_lt (reverse_weight hn)

theorem Block.local_bound (b : Block S n) (hn : 16 ≤ n)
    (hp : Primes S) (hm : 0 < m) (hu : UnitAt P (modulus m S)) :
    #(tail P m S (threshold n)) * 2^(target n+1) ≤ 2^#S +
      #(tail P m S (threshold (n^2))) * 2^(target (n^2)) := by
  have a := (b.frame hn hp hm hu).count
  apply (Nat.mul_le_mul_right _ a).trans
  rw [b.count]
  exact (price hn).bound _

theorem Block.extend (b : Block S n) (hn : 16 ≤ n) (s : S ⊆ T)
    (hp : Primes T) (hm : 0 < m) (hu : UnitAt P (modulus m T)) :
    #(tail P m T (threshold n)) * 2^(target n+1) ≤ 2^#T +
      #(tail P m T (threshold (n^2))) * 2^(target (n^2)) := by
  have local_step (x) (hx : x ∈ (T \ S).powerset) :
      #(tail P (modulus m x) S (threshold n)) * 2^(target n+1) ≤ 2^#S +
      #(tail P (modulus m x) S (threshold (n^2))) * 2^(target (n^2)) := by
    have a := mem_powerset.mp hx
    have i : x ⊆ T := fun p h => (mem_sdiff.mp (a h)).1
    apply b.local_bound hn (hp.sub s) (mul_pos hm (hp.sub i).pos)
    change UnitAt P (modulus m x * mult S)
    rw [← modulus_up m (pieces a (Subset.refl S)).1]
    exact hu.down (mul_dvd_mul_left m
      (prod_dvd_prod_of_subset (x ∪ S) T _ (union_subset i s)))
  have t := sum_le_sum local_step
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_powerset,← pow_add,
    card_sdiff_add_card_eq_card s,← sum_mul,← sum_mul] at t
  rw [count_parts P m (threshold n) s,count_parts P m (threshold (n^2)) s]
  exact t

#print axioms count_parts
#print axioms Block.frame
#print axioms Block.local_bound
#print axioms Block.extend

end Dyadic
end ThreeCubesResearch.SCrit
