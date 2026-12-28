import Dec28CubeBounds

/-! Balancing the degree 34 argument with its degree 38 cube factor. -/
namespace ThreeCubesResearch.CubeFactor

variable {u n m v : ℤ}

def scale : ℤ := 10000^6 * 729^5

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem grown_bound (hu : 1≤u) :
    1 ≤ -grown u ∧ (-grown u)^2 ≤ scale*layer u^17 := by
  obtain ⟨ha,hr,hs⟩ := layer_bound hu
  obtain ⟨h1,h2⟩ := expanded_bound hu
  have hl : 1≤layer u := by omega
  have he : -grown u=u*(-expandRoot u)^3 := by unfold grown;ring
  rw [he]
  have hua : u≤arg u := by unfold arg;norm_num;omega
  constructor
  · have : 0 < u * (-expandRoot u)^3 := by positivity
    omega
  calc
    _ ≤ (arg u*(10000*arg u^3*layer u^2)^3)^2 := by gcongr
    _ = 10000^6 * (arg u^4)^5 * layer u^12 := by ring
    _ ≤ (10000:ℤ)^6 * (729*layer u)^5 * layer u^12 := by gcongr
    _ = scale * layer u^17 := by unfold scale;ring

theorem factor_bound (hu : 1≤u) :
    u < factor u ∧ (-grown u)^133 ≤ scale^7 * factor u^119 := by
  obtain ⟨_,hr,_⟩ := layer_bound hu
  obtain ⟨h1,h2⟩ := grown_bound hu
  have hl : 1≤layer u := by omega
  have hs := scale_pos
  constructor
  · unfold factor
    nlinarith
  calc
    _ = ((-grown u)^2)^7 * (-grown u)^119 := by ring
    _ ≤ (scale * layer u^17)^7 * (1-grown u)^119 := by gcongr; omega
    _ = scale^7 * factor u^119 := by rw [factor];ring

end ThreeCubesResearch.CubeFactor
