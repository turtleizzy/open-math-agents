import Dec30QCRayTests
import Dec30QCKitMenu

/-! A projective menu of compatible global rows at exact exponent four thirds. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n : ℤ}

def rayCount (r : ℕ) := (3^(r+1)-1)/2

theorem ray_menu (hn : GoodTarget n) (r : ℕ) : Menu n r (rayCount r) := by
  obtain ⟨b,_⟩ := get_base (r+1) 1
  obtain ⟨F,h,cp⟩ := b.primitive_set hn
  apply gather hn (fun d => (F d).places) (ray_card _)
  · exact fun d => (F d).place_row (b.no_cube d)
  exact fun s hs l => (b.place_tests F h cp).cover s hs (by omega)

theorem ray_iff (nz : n ≠ 0) (r : ℕ) :
    Menu n r (rayCount r) ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) :=
  ⟨Menu.mod9,fun h => ray_menu ⟨nz,h⟩ r⟩

theorem forty (nz : n ≠ 0) :
    Menu n 3 40 ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := ray_iff nz 3

#print axioms ray_iff
#print axioms forty

end Kit

end ThreeCubesResearch.QC
