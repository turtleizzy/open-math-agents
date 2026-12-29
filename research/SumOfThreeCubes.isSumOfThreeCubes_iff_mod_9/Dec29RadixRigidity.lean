import Dec29RadixLine
import Dec29RadixPlane

/-! Using the same integer tail identifies the squares of the limits in different completions. -/
namespace ThreeCubesResearch.Radix

open XS (Represented)

variable {q : ℕ} (x y z : Digits q) {n : ℤ}

/-- One rational value works at every prime after the same starting index. -/
theorem support_square (hn : ¬ Represented n) (J : ℕ) :
    ∃ s : ℚ, ∀ {K : Type} [Field K] [CharZero K] {X Y Z : K},
      Support x y z n J X Y Z → (s:K)=X^2 := by
  have hn' : n≠0 := fun h => hn ⟨0,0,0,by simp [h]⟩
  by_cases active : ∃ i ≥ J, x.step i≠0 ∨ y.step i≠0 ∨ z.step i≠0
  · obtain ⟨i,hi,nv⟩ := active
    by_cases pair : ∃ j ≥ J, y.step i*z.step j-z.step i*y.step j ≠ 0 ∨
        z.step i*x.step j-x.step i*z.step j ≠ 0 ∨
        x.step i*y.step j-y.step i*x.step j ≠ 0
    · obtain ⟨j,hj,indep⟩ := pair
      refine ⟨normal (x.val J) (y.val J) (z.val J) (x.step i) (y.step i) (z.step i)
        (x.step j) (y.step j) (z.step j) n, ?_⟩
      intro K _ _ X Y Z H
      exact plane_coordinate hn' indep (H.tangent i hi) (H.tangent j hj) H.plane
    · push Not at pair
      refine ⟨(along (x.val J) (y.val J) (z.val J) (x.step i) (y.step i) (z.step i) n)^2, ?_⟩
      intro K _ _ X Y Z H
      obtain ⟨t,ex,ey,ez⟩ := H.line nv pair
      rw [Rat.cast_pow,line_coordinate hn ex ey ez (H.tangent i hi) H.value]
  · push Not at active
    refine ⟨(x.val J:ℚ)^2, ?_⟩
    intro K _ _ X Y Z H
    have h : X=(x.val J:K) := by
      simpa using H.form 1 0 0 (fun i hi => by simp [(active i hi).1])
    rw [Rat.cast_pow,Rat.cast_intCast,h]

theorem common_square (hn : ¬ Represented n) (hq : 0 < q) (acc : Accurate x y z n)
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hp : p ∣ q) (hl : l ∣ q) :
    ∃ s : ℚ, (s:ℚ_[p])=(x.point hp)^2 ∧ (s:ℚ_[l])=(x.point hl)^2 := by
  obtain ⟨a,ha⟩ := tail_support x y z hp hq.ne' acc
  obtain ⟨b,hb⟩ := tail_support x y z hl hq.ne' acc
  obtain ⟨s,hs⟩ := support_square x y z hn (max a b)
  exact ⟨s,hs (ha _ (le_max_left a b)),hs (hb _ (le_max_right a b))⟩

theorem Accurate.rotate {x y z : Digits q} (acc : Accurate x y z n) : Accurate y z x n := by
  intro r
  obtain ⟨M,hM⟩ := acc r
  refine ⟨M,fun j hj => ?_⟩
  convert hM j hj using 1
  ring

#print axioms support_square
#print axioms common_square
#print axioms Accurate.rotate

end ThreeCubesResearch.Radix
