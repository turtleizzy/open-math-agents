import Dec30NXCommonCriterion

/-! All finite subset-products of one infinite sequence lift simultaneously in finite blocks. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {n m σ : ℤ}

def stepScale (n : ℤ) := scale n (fun _ => 2)

theorem ArrayRows.products (h : ArrayRows n σ) (f : ℕ → ℕ) (b : ∀ j, Eligible n (f j))
    (e : ℕ → ℕ) (q : ∀ j, stepScale n j∣e j) (r : ℕ) (hm : m≠0) (L : ℤ) :
    ∃ z : ℤ, L < |z| ∧ ∀ S : Finset ℕ, S ⊆ Finset.range r →
      ∃ x y : ℤ, m∣x+y-1 ∧
        z^3+(σ*∏ j ∈ S, (f j:ℤ)^(e j))^3*(x^2-x*y+y^2)=n := by
  let ι := ↥((Finset.range r).powerset)
  let a : ι → ℕ → ℕ := fun i j => if j∈i.val then f j else 1
  have v (j : ℕ) : width (fun i => a i j)≤2 := by
    apply le_trans _ (Finset.card_le_two (a:=f j) (b:=1))
    apply Finset.card_le_card
    intro t l
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
    unfold a
    split <;> simp
  have t (i : ι) (j : ℕ) : Eligible n (a i j) := by
    unfold a;split
    · exact b j
    exact eligible_one _
  obtain ⟨z,u,c⟩ := h (fun _ => 2) e q ι a t v r m hm L
  refine ⟨z,u,fun S l => ?_⟩
  let i : ι := ⟨S,Finset.mem_powerset.mpr l⟩
  have g : ∏ j ∈ Finset.range r, (a i j:ℤ)^(e j) = ∏ j ∈ S, (f j:ℤ)^(e j) := by
    rw [←Finset.prod_subset l (f:=fun j => (a i j:ℤ)^(e j))]
    · exact Finset.prod_congr rfl (fun j e => by simp [a,i,e])
    exact fun j _ s => by simp [a,i,s]
  simpa only [g] using c i

#print axioms ArrayRows.products

end Common

end ThreeCubesResearch.NX
