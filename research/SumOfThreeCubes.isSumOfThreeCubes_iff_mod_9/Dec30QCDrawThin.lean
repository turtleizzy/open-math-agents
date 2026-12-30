import Dec30QCDrawWindow
import Dec30QCDrawDensity

/-! Projective separation fails on a quantitatively small set of samples. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

open Finset

theorem union_count {ι κ : Type} [DecidableEq κ] {I : Finset ι}
    {S : ι → Finset κ} {r s : ℕ} (f : ∀ i ∈ I, (S i).card * r ≤ s) :
    (I.biUnion S).card * r ≤ I.card*s := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum f

variable {m : ℤ} {A : Anchor m} {K : Pack A} {L q g D : ℕ}

namespace Pack.Plan

variable (w : K.Plan)

noncomputable def sliceSet (L q g : ℕ) (v : Vec) : Finset (K.Sample L) := by
  classical
  exact univ.filter fun x => Slice q g v (w.u x) (w.v x)

theorem slice_count (hq : 0 < q) (ql : q ∣ L) (gq : g ∣ q) (v : Vec) :
    (w.sliceSet L q g v).card * (q/g)^2 ≤
      A.B^8 * 24^q.primeFactors.card * Fintype.card (K.Sample L) := by
  have d := Nat.div_dvd_of_dvd gq
  have t : 0 < q/g := Nat.div_pos (Nat.le_of_dvd hq gq) (Nat.pos_of_dvd_of_pos gq hq)
  have h : w.Flat (w.sliceSet L q g v) (q/g) := by
    intro x hx y hy
    simp only [sliceSet,mem_filter] at hx hy
    exact Slice.same hq hx.2 hy.2
  apply (w.density _ t (dvd_trans d ql) h).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) (card_le_card (Nat.primeFactors_mono d hq.ne'))))

theorem block_count (hq : 0 < q) (ql : q ∣ L) (gq : g ∣ q) (gd : g ≤ D) :
    ((Window D g).biUnion (w.sliceSet L q g)).card * q^2 ≤
      (3*D)^3 * (A.B^8 * 24^q.primeFactors.card * Fintype.card (K.Sample L)) := by
  let C := A.B^8 * 24^q.primeFactors.card * Fintype.card (K.Sample L)
  let W := Window D g
  let t := (W.biUnion (w.sliceSet L q g)).card
  calc
    t*q^2 = t*(q/g)^2*g^2 := by
      rw [mul_assoc,← mul_pow,Nat.div_mul_cancel gq]
    _ ≤ W.card*C*g^2 :=
      Nat.mul_le_mul_right _ (union_count fun v _ => w.slice_count hq ql gq v)
    _ = W.card*g^2*C := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (window gd)

noncomputable def thin (L q D : ℕ) : Finset (K.Sample L) := by
  classical
  exact univ.filter fun x => ¬ Wide q (w.u x) (w.v x) D

theorem mem_thin (x : K.Sample L) :
    x ∈ w.thin L q D ↔ ¬ Wide q (w.u x) (w.v x) D := by
  simp [thin]

theorem thin_count (hq : 0 < q) (ql : q ∣ L) (D : ℕ) :
    (w.thin L q D).card * q^2 ≤
      q.divisors.card * (3*D)^3 * (A.B^8 * 24^q.primeFactors.card * Fintype.card (K.Sample L)) := by
  classical
  let I := q.divisors.filter fun g => g ≤ D
  let S := fun g => (Window D g).biUnion (w.sliceSet L q g)
  have sub : w.thin L q D ⊆ I.biUnion S := by
    intro x e
    obtain ⟨g,hg,gd,v,hv,iv⟩ := narrow hq ((w.mem_thin _).mp e)
    exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,gd⟩,
      mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,iv⟩⟩⟩
  rw [mul_assoc q.divisors.card]
  apply (Nat.mul_le_mul_right _ (card_le_card sub)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (show I.card ≤ q.divisors.card from card_filter_le ..))
  apply union_count
  intro g h
  obtain ⟨hg,gd⟩ := mem_filter.mp h
  exact w.block_count hq ql (Nat.mem_divisors.mp hg).1 gd

#print axioms thin_count

end Pack.Plan

end Draw

end ThreeCubesResearch.QC
