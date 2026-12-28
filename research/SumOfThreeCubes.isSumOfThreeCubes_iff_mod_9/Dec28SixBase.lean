import Dec28CompressRegular

/-! An integral binary cubic whose leading square factors give a three-cube representation. -/
namespace ThreeCubesResearch.Sixth

open SumOfThreeCubes

variable {a b c m n r : ℤ}

def coeff (a b : ℤ) := a^6-b^6
def level (a b c m : ℤ) := m^3+2*c^3*coeff a b

theorem shift (h : b*r=a*(m+c*a^2)) :
    level a b c m=(r-c*b^2)^3+(-r-c*b^2)^3+(m+2*c*a^2)^3 := by
  have e := congrArg (fun w : ℤ => w^2) h
  unfold level coeff
  linear_combination 6*c*e

theorem represents (h : b∣m+c*a^2) : IsSumOfThreeCubes (level a b c m) := by
  obtain ⟨d,e⟩ := h
  exact ⟨_,_,_,shift (r:=a*d) (by rw [e];ring)⟩

theorem shifted (h : b∣m+c*a^2) (e : level a b c m=n) : IsSumOfThreeCubes n :=
  e ▸ represents h

theorem align (a b c d : ℤ) :
    IsSumOfThreeCubes (level a b c (d*b-c*a^2)) :=
  represents (by simp [dvd_mul_left])

theorem forced (h : b∣m+c*a^2) :
    level a b c m ≡ (c*a^2)^3 [ZMOD b] := by
  have he : m ≡ -(c*a^2) [ZMOD b] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa using h))
  unfold level coeff
  have hb := (Int.modEq_zero_iff_dvd.mpr (dvd_refl b)).pow 6
  convert (he.pow 3).add (((Int.ModEq.refl (n:=b) (a^6)).sub hb).mul_left (2*c^3)) using 1
  ring

#print axioms shifted

end ThreeCubesResearch.Sixth
