import Dec30RNSeries

/-! A single countable sequence of rows at the critical exponent. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


open Filter

theorem series (h : QC.Kit.GoodTarget m) : ∃ C T, Series m C T := by
  obtain ⟨C,c,w⟩ := laws h
  choose F a b using fun n => finite_cover
    (w (Nat.factorial n) (Nat.factorial_pos n)) (Nat.factorial_pos n) n
  choose T u using fun i q =>
    stabilize (fun n => F n i q) (fun n => (a n i).small q)
  have t (i) := limit_row (F:=fun n => F n i) (fun n => a n i) (u i)
  refine ⟨C,T,c,fun i => (t i).1,fun i => (t i).2,?_⟩
  intro j p q v d
  have z : ∀ᶠ n in QC.Draw.U, ∀ i ∈ range j, F n i q = T i q :=
    (eventually_all_finset _).mpr fun i _ => u i q
  have l : ∀ᶠ n in QC.Draw.U, j ≤ n :=
    (eventually_ge_atTop j).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨n,e,g,r⟩ := (z.and (l.and (large v))).exists
  obtain ⟨k,ok,y⟩ := b n j p g q r d
  exact ⟨k,fun i hi => by rw [←e i hi];exact ok i hi,y⟩

theorem series_iff (nz : m ≠ 0) :
    (∃ C T, Series m C T) ↔ ¬ (m ≡ 4 [ZMOD 9] ∨ m ≡ 5 [ZMOD 9]) := by
  constructor
  · rintro ⟨_,_,h⟩
    exact row_mod9 (h.row 0)
  exact fun h => series ⟨nz,h⟩

#print axioms series
#print axioms series_iff

end
end ThreeCubesResearch.RN
