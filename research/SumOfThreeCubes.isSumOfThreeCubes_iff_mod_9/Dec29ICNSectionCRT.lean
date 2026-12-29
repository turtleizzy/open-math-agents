import Dec29ICNSectionSieve

/-! Multiply independent sieves. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Finset
open scoped Classical

variable {m n : ℕ} {r s : ℝ}

private def merge (h : Nat.Coprime m n) (a : Triple (ZMod m) × Triple (ZMod n)) :
    Triple (ZMod (m*n)) :=
  let f := (ZMod.chineseRemainder h).symm
  (f (a.1.1,a.2.1),f (a.1.2.1,a.2.2.1),f (a.1.2.2,a.2.2.2))

private theorem merge_cast (h : Nat.Coprime m n) (x y z : ℤ) :
    merge h (cast3 m x y z,cast3 n x y z)=cast3 (m*n) x y z := by
  have f (a : ℤ) : (ZMod.chineseRemainder h).symm ((a:ZMod m),(a:ZMod n))=
      (a:ZMod (m*n)) := by
    rw [RingEquiv.symm_apply_eq,map_intCast]
    rfl
  simp only [merge,cast3,f]

theorem Sift.mul (h : Nat.Coprime m n) (a : Sift m r) (b : Sift n s) :
    Sift (m*n) (r*s) := by
  obtain ⟨A,ha,la⟩ := a
  obtain ⟨B,hb,lb⟩ := b
  refine ⟨(A ×ˢ B).image (merge h),?_,?_⟩
  · intro x y z e
    exact mem_image.mpr ⟨_,mem_product.mpr ⟨ha x y z e,hb x y z e⟩,merge_cast h x y z⟩
  calc
    _ ≤ ((A ×ˢ B).card : ℝ) := by exact_mod_cast card_image_le
    _ = (A.card:ℝ)*B.card := by rw [card_product,Nat.cast_mul]
    _ ≤ ((m:ℝ)^3*r)*((n:ℝ)^3*s) := mul_le_mul la lb (by positivity) (le_trans (by positivity) la)
    _ = _ := by rw [Nat.cast_mul];ring

def usable (p : ℕ) : Prop := p.Prime ∧ p%9=4 ∧ 100≤p

theorem sift_many (S : Finset ℕ) (h : ∀ p ∈ S, usable p) :
    Sift (∏ p ∈ S,p^2) (∏ p ∈ S,factor p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨univ,fun _ _ _ _ => mem_univ _,by simp [Triple,ZMod.card]⟩
  | @insert p S hp ih =>
    obtain ⟨prime,ap,large⟩ := h p (mem_insert_self p S)
    have sub : ∀ q ∈ S, usable q := fun q hq => h q (mem_insert_of_mem hq)
    have cop : Nat.Coprime (p^2) (∏ q ∈ S,q^2) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact ((Nat.coprime_primes prime (sub q hq).1).mpr
        (fun he => hp (he ▸ hq))).pow _ _
    letI : Fact p.Prime := ⟨prime⟩
    rw [prod_insert hp,prod_insert hp]
    exact Sift.mul cop (sift_prime ap large) (ih sub)

#print axioms Sift.mul
#print axioms sift_many
end ThreeCubesResearch.ICN.Section
