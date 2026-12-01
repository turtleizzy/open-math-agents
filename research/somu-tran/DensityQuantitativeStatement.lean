import DensityQuantitative

namespace SomuTran.Density.SourceStatement
open Filter Topology

/-- Count all nonnegative ordinary indices, exactly as in the paper. -/
noncomputable def representationCount (s n : ℕ) :=
  (Set.ofPred fun k : ℕ => ∃ p : ℕ, 0 < p ∧ Nat.IsPractical p ∧
    n=p+Nat.polygonalNumber s k).ncard

theorem representationCount_eq {s : ℕ} (hs : 4 ≤ s) (n : ℕ) :
    representationCount s n=(practicalIndices s n).card := by
  classical
  have he : (Set.ofPred fun k : ℕ => ∃ p : ℕ, 0 < p ∧ Nat.IsPractical p ∧
      n=p+Nat.polygonalNumber s k) = (practicalIndices s n : Set ℕ) := by
    ext k
    simp only [Finset.mem_coe,practicalIndices,Finset.mem_filter,
      Finset.mem_range,ordinary_eq_polygonalNumber hs]
    constructor
    · rintro ⟨p,hp,hpr,he⟩
      have hk : k ≤ Nat.polygonalNumber s k := by unfold Nat.polygonalNumber; omega
      exact ⟨by omega,by omega,by rwa [show n-Nat.polygonalNumber s k=p by omega]⟩
    · rintro ⟨_,hpos,hpr⟩
      exact ⟨n-Nat.polygonalNumber s k,hpos,hpr,by omega⟩
  unfold representationCount
  rw [he,Set.ncard_coe_finset]

/-- The positive-integer convention [1,X] has no more exceptions than [0,X),
since zero always has zero representations. -/
private lemma positive_interval_le {s : ℕ} (hs : 4 ≤ s) (X : ℕ) {t : ℝ} (ht : 0 < t) :
    (((Finset.Icc 1 X).filter fun n => (representationCount s n:ℝ)<t).card:ℝ) ≤
      sparseCount s X t := by
  classical
  let A := (Finset.Icc 1 X).filter fun n => (representationCount s n:ℝ)<t
  let B := (Finset.range X).filter fun n => ((practicalIndices s n).card:ℝ)<t
  let f (n : ℕ) := if n=X then 0 else n
  have hz : practicalIndices s 0=∅ := by ext k; simp [practicalIndices]
  have hm (n : ℕ) (hn : n∈A) : f n∈B := by
    obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hr
    by_cases hx : n=X
    · have h0 : 0<X := by omega
      simpa [f,hx,B,hz,h0] using ht
    · have hn' : n<X := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [f,hx] using hn'),
        by simpa [f,hx,representationCount_eq hs] using hc⟩
  have hi : (A:Set ℕ).InjOn f := by
    intro n hn m hm he
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp [f] at he
    split_ifs at he <;> omega
  have h := Finset.card_le_card_of_injOn f hm hi
  change (A.card:ℝ) ≤ (propCount _ X:ℝ)
  rw [propCount_eq]
  exact_mod_cast h

/-- Outside a stretched-exponentially small exceptional proportion, the number
of distinct indices grows at least as exp(log X/(10000 log log X)).  The
counting interval is all positive integers up to and including X. -/
theorem quantitative_multiplicity {s : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.Icc 1 X).filter fun n => (representationCount s n:ℝ) <
        Real.exp ((1/10000)*Real.log X / Real.log (Real.log X))).card:ℝ) ≤
          5*(X:ℝ)*Real.exp (-((Real.log X)^η)) := by
  obtain ⟨η,hη,h⟩ := SomuTran.Density.quantitative_multiplicity hs h0 h4
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with X hX
  exact (positive_interval_le hs X (Real.exp_pos _)).trans hX

end SomuTran.Density.SourceStatement

#print axioms SomuTran.Density.SourceStatement.representationCount_eq
#print axioms SomuTran.Density.SourceStatement.quantitative_multiplicity
