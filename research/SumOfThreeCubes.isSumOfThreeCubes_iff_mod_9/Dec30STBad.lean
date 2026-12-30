import Dec30STSize

/-! Bounding all failures of a cubic test by combining the two nontrivial labels. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {p k d e : ℕ} [hp : Fact p.Prime]

theorem unity (u : 3*k+1=p) {x : ZMod p} (n : x≠0) : (x^k)^3=1 := by
  rw [←pow_mul,show k*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one n]

theorem cyclo {F : Type*} [Field F] {x : F} (i : x^3=1) (n : x≠1) :
    x^2+x+1=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr n)
  linear_combination i

theorem either_label {F : Type*} [Field F] {x y : F}
    (i : x^3=1) (j : y^3=1) (n : x≠1) (m : y≠1) : y=x ∨ y=x^2 := by
  have a := cyclo i n
  have b := cyclo j m
  by_cases h : y=x
  · exact .inl h
  have c : y+x+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination b-a
  right
  linear_combination c-a

noncomputable def misses (k : ℕ) (s : Finset (ZMod p)) (f : (ZMod p)[X]) :=
  s.filter (fun x => (f.eval x)^k≠1)

theorem bad_count (u : 3*k+1=p) (n : 0< e) (q : 1000000*e^2< p)
    (f : (ZMod p)[X]) (w : f.natDegree≤3*e) (j : Simple p f)
    (s : Finset (ZMod p)) (h : ∀ x ∈ s, f.eval x≠0) :
    25*(misses k s f).card ≤ 18*p := by
  let part : ZMod p → Finset (ZMod p) := fun a => s.filter (fun x => (f.eval x)^k=a)
  have low (a : ZMod p) : 25*(part a).card ≤ 9*p := by
    refine estimate u n q f w j a _ ?_
    intro x r
    exact ⟨(mem_filter.mp r).2,h x (mem_filter.mp r).1⟩
  rcases (misses k s f).eq_empty_or_nonempty with v|⟨y,i⟩
  · simp [v]
  let a := (f.eval y)^k
  have l : misses k s f ⊆ part a ∪ part (a^2) := by
    intro x r
    obtain ⟨hx,bx⟩ := mem_filter.mp r
    obtain ⟨hy,by'⟩ := mem_filter.mp i
    rcases either_label (unity u (h y hy)) (unity u (h x hx)) by' bx with z|z
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,z⟩)
  have := (Finset.card_le_card l).trans (Finset.card_union_le _ _)
  have l₁ := low a
  have l₂ := low (a^2)
  omega

#print axioms bad_count

end ThreeCubesResearch.ST
