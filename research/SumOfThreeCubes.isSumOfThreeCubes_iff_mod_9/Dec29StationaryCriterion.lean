import Dec29StationaryUniform
import Dec29StationaryHard
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! The exact obstruction to short solutions in all translated boxes at powers of three. -/
namespace ThreeCubesResearch.Stationary

open SumOfThreeCubes

theorem admissible_iff_cover (n : ℤ) :
    (¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      ∀ j : ℕ, 0 < j → Cover n (3^(j*7+1)) (310001*3^(j*4)) := by
  constructor
  · intro h j hj
    by_cases ha : n % 9 = 3 ∨ n % 9 = 6
    · intro X Y Z
      obtain ⟨x,y,z,w,he,_,hx,hy,hz⟩ := hard ha hj X Y Z
      have hb : (177:ℤ)*3^(j*4) < 310001*3^(j*4) := by
        gcongr
        norm_num
      exact ⟨x,y,z,Int.modEq_iff_dvd.mpr ⟨-w,by linear_combination -he⟩,
        hx.trans_lt hb,hy.trans_lt hb,hz.trans_lt hb⟩
    intro X Y Z
    unfold Int.ModEq at h
    obtain ⟨x,y,z,he,hs⟩ := binary_all (n:=n) (j*4) (by omega) X Y Z
    exact ⟨x,y,z,he.of_dvd (pow_dvd_pow _ (by omega)),hs⟩
  intro h
  obtain ⟨x,y,z,he,_⟩ := h 1 (by decide) 0 0 0
  have hm : n ≡ x^3+y^3+z^3 [ZMOD 9] := he.of_dvd (by decide)
  have ha := mod_9_of_isSumOfThreeCubes (x^3+y^3+z^3) ⟨x,y,z,rfl⟩
  unfold Int.ModEq at *
  omega

#print axioms admissible_iff_cover

end ThreeCubesResearch.Stationary
