import Dec30QCProjMenu
import Dec30QCSolidIff

/-! Exact integral criterion using twelve homogeneous quadrics and one mark. -/
namespace ThreeCubesResearch.QC

namespace Proj

open SumOfThreeCubes Flag.Solid

def Search (n M : ℤ) : Prop := ∃ c q j, Menu n M c q ∧ Quad n c q j ∧ mark n j=q.norm

theorem represents {n M : ℤ} (h : Search n M) :
    IsSumOfThreeCubes n := by
  obtain ⟨c,q,j,g,v,e⟩ := h
  have c₀ : c ≠ 0 := by have := g.first.1; omega
  obtain ⟨x,y,z,d,_,_,_,_,hd,he⟩ := decode v g.nz c₀ g.good g.cop.of_mul_left_left.of_mul_left_right
  have d₁ : d=1 := mul_left_cancel₀ g.nz (by rw [←hd,e,mul_one])
  exact ⟨x,y,z,by simpa [d₁] using he.symm⟩

theorem search_iff {n M : ℤ} (hM : 0 < M) (hr : Reduced n) (hn : ¬∃ i : ℤ, i^3=n) :
    IsSumOfThreeCubes n ↔ Search n M := by
  refine ⟨?_,represents⟩
  rintro ⟨x,y,z,eq⟩
  have choosePair {u v w : ℤ} (e : u^3+v^3+w^3=n) (hu : ¬3 ∣ u+w) : Search n M := by
    obtain ⟨a,q,j,g,t,h,_⟩ := encode hn hM e
      (Flag.Solid.primitive hr (by rw [add_comm (v^3),e])) hu
    exact ⟨a,q,j,g,t,h⟩
  by_cases h : 3 ∣ x+z
  · by_cases i : 3 ∣ y+z
    · by_cases k : 3 ∣ x+y
      · exact (Flag.Solid.primitive hr eq.symm 3 (by decide) ⟨by omega,by omega,by omega⟩).elim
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
    (represents (g n ha hr hn))

#print axioms represents
#print axioms search_iff
#print axioms criterion

end Proj

end ThreeCubesResearch.QC
