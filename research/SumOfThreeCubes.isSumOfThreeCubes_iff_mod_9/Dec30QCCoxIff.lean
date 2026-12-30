import Dec30QCCoxMenu
import Dec30QCSolidIff

/-! An exact criterion with finite twists, eighteen homogeneous quadrics and one prescribed cubic coefficient. -/
namespace ThreeCubesResearch.QC

namespace Cox

open SumOfThreeCubes Flag.Solid

def Search (n M : ℤ) : Prop := ∃ a q j, Menu n M a q ∧ Quad n a q j ∧ mark n j=a

theorem represents {n M : ℤ} (hn : ¬∃ i : ℤ, i^3=n) (h : Search n M) :
    IsSumOfThreeCubes n := by
  obtain ⟨a,q,j,g,v,e⟩ := h
  obtain ⟨x,y,z,d,_,hd,he⟩ := decode hn g.ha.ne' g.hq.ne' g.cop.of_mul_left_left
    v (by rw [e]; exact g.ha.ne')
  have d₁ : d=1 := mul_left_cancel₀ g.ha.ne' (by rw [←hd,e,mul_one])
  exact ⟨x,y,z,by simpa [d₁] using he.symm⟩

theorem search_iff {n M : ℤ} (hM : 0 < M) (hr : Reduced n) (hn : ¬∃ i : ℤ, i^3=n) :
    IsSumOfThreeCubes n ↔ Search n M := by
  refine ⟨?_,represents hn⟩
  rintro ⟨x,y,z,eq⟩
  have choosePair {u v w : ℤ} (e : u^3+v^3+w^3=n) (hu : ¬3 ∣ u+w) : Search n M := by
    obtain ⟨a,q,j,g,t,h⟩ := encode hM hn e
      (primitive hr (by rw [add_comm (v^3),e])) hu
    exact ⟨a,q,j,g,t,by simpa using h.mark_eq⟩
  by_cases h : 3 ∣ x+z
  · by_cases i : 3 ∣ y+z
    · by_cases k : 3 ∣ x+y
      · exact (primitive hr eq.symm 3 (by decide) ⟨by omega,by omega,by omega⟩).elim
      · exact choosePair (v:=z) (by linear_combination -eq) k
    · exact choosePair (v:=x) (by linear_combination -eq) i
  · exact choosePair eq.symm h

theorem criterion {M : ℤ} (hM : 0 < M) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Reduced n →
      (¬∃ i : ℤ, i^3=n) → Search n M := by
  refine ⟨fun f n ha hr hn => (search_iff hM hr hn).mp ((f n).mpr ha),?_⟩
  intro g
  refine (solid_iff (by decide : (0:ℤ) < 30) dvd_rfl).mpr ?_
  intro n ha hr hn
  exact (found_iff hr hn (by decide : (0:ℤ) < 30) dvd_rfl).mp
    (represents hn (g n ha hr hn))

#print axioms represents
#print axioms search_iff
#print axioms criterion

end Cox

end ThreeCubesResearch.QC
