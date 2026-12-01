import A167485.Progressions
import A167485.LargePairs

namespace A167485

open Finset

theorem interval_seed (P B : Finset ℕ) (X d K J : ℕ)
    (hd : 0 < d) (hK : 0 < K) (hJ : 4*X ≤ J^2)
    (bound : ∀ p ∈ P, p ≤ X) (units : ∀ p ∈ P, p.Coprime d)
    (cardB : B.card = K) (lowerB : B ⊆ P) (upperB : B.image (·+d) ⊆ P)
    (crossB : Disjoint B (B.image (·+d)))
    (cap : 2*K + d + d*(X/d/K+1)*(2*J) ≤ P.card) (budget : K+J+d ≤ X) :
    ∃ a ≤ X^2, ∀ n, a ≤ n → n ≤ a+2*X → n ∈ P.subsetSum := by
  classical
  let U := B ∪ B.image (·+d)
  let a₀ := ∑ p ∈ B, p
  have Usub : U ⊆ P := union_subset lowerB upperB
  have Ucard : U.card = 2*K := by
    rw [show U.card=B.card+(B.image (·+d)).card from card_union_of_disjoint crossB,
      card_image_of_injective _ (add_left_injective d),cardB]
    omega
  have ap1 : ∀ t ≤ K, a₀+d*t ∈ U.subsetSum := by
    intro t ht
    have first := extend_pairs B id (·+d) (fun _ => 1) ∅ 0 d 0 (by simp)
      (by simp) (by simp) Function.injective_id.injOn (add_left_injective d).injOn
      (by simpa using crossB) (by simp)
    simpa [a₀,U,cardB] using first t (by simpa [cardB] using ht)
  have cardUnused : (P \ U).card = P.card-2*K := by rw [card_sdiff_of_subset Usub,Ucard]
  obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (s := P \ U) (n := d) (by omega)
  let Q := (P \ U) \ R
  have Qcard : Q.card = P.card-2*K-d := by rw [show Q.card=(P \ U).card-R.card from card_sdiff_of_subset hR,hRc,cardUnused]
  have Qsub : Q ⊆ P := sdiff_subset.trans sdiff_subset
  obtain ⟨lo,hi,v,il,ih,hcross,props⟩ := large_pairs Q X K d J hK hd
    (fun p hp => bound p (Qsub hp)) (by omega)
  let V := univ.image lo ∪ univ.image hi
  have Vsub : V ⊆ Q := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (props i).1
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (props i).2.1
  have UV : Disjoint U V := by
    refine disjoint_left.mpr fun p hp hv => ?_
    exact (mem_sdiff.mp (mem_sdiff.mp (Vsub hv)).1).2 hp
  let A := a₀ + ∑ i, lo i
  let L := K + ∑ i, v i
  have ap : ∀ t ≤ L, A+d*t ∈ (U ∪ V).subsetSum :=
    extend_pairs univ lo hi v U a₀ d K ap1 (fun i _ => (props i).2.2.1)
      (fun i _ => (Nat.le_succ_of_le (props i).2.2.2.2)) il.injOn ih.injOn hcross UV
  have Rfree : Disjoint (U ∪ V) R := by
    refine disjoint_left.mpr fun p hp hr => ?_
    rcases mem_union.mp hp with h | h
    · exact (mem_sdiff.mp (hR hr)).2 h
    · exact (mem_sdiff.mp (Vsub h)).2 hr
  have Rsub : R ⊆ P := hR.trans sdiff_subset
  have totalSub : U ∪ V ∪ R ⊆ P := union_subset (union_subset Usub (Vsub.trans Qsub)) Rsub
  have width : 4*X ≤ L := by
    have inc : (∑ _i : Fin J, J) ≤ ∑ i : Fin J, v i := sum_le_sum fun i _ => (props i).2.2.2.1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at inc
    dsimp [L]
    rw [pow_two] at hJ
    omega
  have hA : A+d*X ≤ X^2 := by
    have lb : a₀ ≤ ∑ _p ∈ B, X := sum_le_sum fun p hp => bound _ (lowerB hp)
    have hb : (∑ i, lo i) ≤ ∑ _i : Fin J, X := sum_le_sum fun i _ => bound _ (Qsub (props i).1)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,cardB] at lb hb
    dsimp [A]
    calc
      _ ≤ K*X+J*X+d*X := by omega
      _ = (K+J+d)*X := by ring
      _ ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ budget
  refine ⟨A+d*X,hA,?_⟩
  intro n hlo hhi
  let _ : NeZero d := ⟨by omega⟩
  apply subsetSum_mono totalSub
  apply fill_residues (U ∪ V) R A L X ap Rfree (fun p hp => units p (Rsub hp)) hRc
    (fun p hp => bound p (Rsub hp)) n hlo
  have hw := Nat.mul_le_mul_left d width
  have hx : X ≤ d*X := Nat.le_mul_of_pos_left _ hd
  nlinarith

end A167485
