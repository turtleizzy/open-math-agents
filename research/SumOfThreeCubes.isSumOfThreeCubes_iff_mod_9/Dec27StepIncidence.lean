import Dec27StepShift

/-! Double counting forces simultaneous cubic residues at three distinct shifts. -/
namespace ThreeCubesResearch.CubicStep
open Polynomial
noncomputable section

variable {p m : ℕ} [Fact p.Prime] {A B : ZMod p}

def domain (A B : ZMod p) := Finset.univ \ ({0,A,B} : Finset (ZMod p))

theorem domain_size (A B : ZMod p) : p ≤ (domain A B).card+3 := by
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ ({0,A,B} : Finset (ZMod p)))
  have ht : ({0,A,B} : Finset (ZMod p)).card≤3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  rw [Finset.card_univ,ZMod.card] at h
  unfold domain
  omega

theorem domain_ne {x : ZMod p} (hx : x∈domain A B) :
    x≠0 ∧ x-A≠0 ∧ x-B≠0 := by
  simpa [domain,sub_ne_zero] using hx

theorem simultaneous (hm : p=3*m+1) (hp : 3000012<p) (hA : A≠0) (hB : B≠0)
    (hAB : A≠B) :
    ∃ x∈domain A B, x^m=1 ∧ (x-A)^m=1 ∧ (x-B)^m=1 := by
  by_contra no
  let S := domain A B
  let I := (Finset.univ : Finset Powers).erase 0
  let R := fun i x => hit ((shift A B i).eval x^m)
  have lo (x) (hx : x∈S) : 18 ≤ ∑ i∈I, R i x := by
    obtain ⟨hx0,hxa,hxb⟩ := domain_ne hx
    have hv := slices (third hm hx0) (third hm hxa) (third hm hxb) (fun h => no ⟨x,hx,h⟩)
    have h0 : R 0 x=0 := by simp [R,shift_eval,hit]
    have he := Finset.sum_erase_add Finset.univ (fun i => R i x) (Finset.mem_univ 0)
    rw [h0,add_zero] at he
    unfold I
    rw [he]
    simpa only [R,shift_eval] using hv
  have hi (i) (hi : i∈I) : 600*(∑ x∈S, R i x) ≤ 2*(1000000+204*p) := by
    obtain ⟨a,ha⟩ := shift_mult hA hB hAB i (Finset.mem_erase.mp hi).1
    apply bad_bound _ a hm hp (shift_ne _ _ _) (shift_deg _ _ _) ha
    intro x hx
    obtain ⟨hx0,hxa,hxb⟩ := domain_ne hx
    simp only [shift,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hxa)) (pow_ne_zero _ hxb)
  have hI : I.card=26 := by
    unfold I Powers
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    simp
  have low := Finset.sum_le_sum lo
  rw [Finset.sum_comm,Finset.sum_const,smul_eq_mul] at low
  have high := Finset.sum_le_sum hi
  rw [←Finset.mul_sum,Finset.sum_const,smul_eq_mul,hI] at high
  have size : p ≤ S.card+3 := domain_size _ _
  omega

#print axioms simultaneous
end
end ThreeCubesResearch.CubicStep
