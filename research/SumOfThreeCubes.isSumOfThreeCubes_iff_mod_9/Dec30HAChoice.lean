import Dec30HAGuarantee

/-! Pointwise and simultaneous height bounds, including arbitrary products of powers of the supplied moduli. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

variable {R : ℕ → ℕ → Vec}

theorem Guarantee.words (h : Guarantee n R) (L : ℕ) :
    ∃ C : ℤ, 0 < C ∧ ∀ (S : Finset ℕ) (m : ℕ), (∀ q ∈ S,0 < q) →
      S.card*m < L → ∃ i < L, ∀ q ∈ Submonoid.closure (S : Set ℕ),
      sz (R i q)^(2*(m+1)) ≤ C^(2*(m+1))*(q:ℤ)^(2*(m+1)+1) := by
  obtain ⟨C,c,t⟩ := h.hit (range L)
  refine ⟨C,c,?_⟩
  intro S m u e
  obtain ⟨i,s,_,f⟩ := t S ∅ (m+1) 1 m u (by simp) (by omega) (by simpa)
  refine ⟨i,mem_range.mp s,?_⟩
  intro q l
  have o : Over ∅ 1 := ⟨by decide,fun _ p d => (p.not_dvd_one d).elim⟩
  simpa only [Nat.mul_one,Short] using f q l 1 o

theorem Guarantee.simultaneous (h : Guarantee n R) (k : ℕ) :
    ∃ C : ℤ, 0 < C ∧ ∀ S : Finset ℕ, (∀ q ∈ S,0 < q) → S.card ≤ k →
      ∃ i ≤ k, ∀ q ∈ Submonoid.closure (S : Set ℕ), sz (R i q)^4 ≤ C^4*(q:ℤ)^5 := by
  obtain ⟨C,c,t⟩ := h.words (k+1)
  refine ⟨C,c,?_⟩
  intro S u l
  obtain ⟨i,s,f⟩ := t S 1 u (by omega)
  exact ⟨i,Nat.le_of_lt_succ s,f⟩

theorem Guarantee.linear (h : Guarantee n R) (k : ℕ) :
    ∃ C : ℤ, 0 < C ∧ ∀ P : Finset ℕ, (∀ p ∈ P,p.Prime) → P.card ≤ k →
      ∃ i ≤ k, ∀ q, Over P q → sz (R i q) ≤ C*q := by
  obtain ⟨C,c,t⟩ := h.hit (range (k+1))
  refine ⟨C,c,?_⟩
  intro P u l
  obtain ⟨i,s,f,_⟩ := t ∅ P 1 1 0 (by simp) u (by decide) (by simpa)
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp s),f⟩

theorem Guarantee.pointwise (h : Guarantee n R) (m : ℕ) (p : 0 < m) :
    ∃ C : ℤ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∃ i < m,
      sz (R i q)^(2*m) ≤ C^(2*m)*(q:ℤ)^(2*m+1) := by
  obtain ⟨C,c,t⟩ := h.words m
  refine ⟨C,c,?_⟩
  intro q s
  obtain ⟨i,u,f⟩ := t {q} (m-1) (by simpa) (by simp; omega)
  rw [Nat.sub_add_cancel p] at f
  exact ⟨i,u,f q (Submonoid.subset_closure (by simp))⟩

theorem two_rows_iff (n : ℤ) :
    (∃ (T U : ℕ → Vec) (C : ℤ), Row n T ∧ Row n U ∧ 0 < C ∧
      ∀ q : ℕ, 0 < q → sz (T q)^4 ≤ C^4*(q:ℤ)^5 ∨ sz (U q)^4 ≤ C^4*(q:ℤ)^5) ↔
    ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨fun ⟨_,_,_,v,_⟩ => valid v,?_⟩
  intro ok
  obtain ⟨R,h⟩ := build ok
  obtain ⟨C,c,k⟩ := h.pointwise 2 (by decide)
  refine ⟨R 0,R 1,C,h.row 0,h.row 1,c,?_⟩
  intro q p
  obtain ⟨i,v,z⟩ := k q p
  interval_cases i
  · exact .inl z
  exact .inr z

#print axioms Guarantee.simultaneous
#print axioms Guarantee.linear
#print axioms Guarantee.pointwise
#print axioms two_rows_iff

end
end ThreeCubesResearch.HA
