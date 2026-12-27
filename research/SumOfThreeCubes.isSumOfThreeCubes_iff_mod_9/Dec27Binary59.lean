import Dec27BinaryPrime
import Dec27NormSquareLimit

/-! Compare the fixed frame obstruction with its variable replacement. -/

namespace ThreeCubesResearch.BinaryFamily.Rotate
open NormSquare.Mob

private instance : Fact (Nat.Prime 59) := ⟨by norm_num⟩

theorem lift59 (l : ℕ) {z : ℤ} (hz : Last z) :
    Ready (50681:ZMod (59^l)) ((41-z:ℤ):ZMod (59^l)) z := by
  have h : (59:ℤ) ∣ 50681 := ⟨859,by norm_num⟩
  have apply_to (r w : ℤ) (hu : ((41-r:ℤ):ZMod 59)≠0)
      (hr : (r:ZMod 59)≠0) (hw : (w:ZMod 59)≠0)
      (he : ((41-r:ℤ):ZMod 59)^3+4*r^3+3*((41-r:ℤ):ZMod 59)*w^2=0) :
      Ready (50681:ZMod (59^l)) ((41-r:ℤ):ZMod (59^l)) r := by
    have g := prime_residue (p:=59) (by decide) l h hu hr hw he
    simpa only [Int.cast_ofNat] using g
  rcases hz with rfl|rfl|rfl
  · apply apply_to 1 34 <;> decide +kernel
  · apply apply_to 3 36 <;> decide +kernel
  · apply apply_to 37 2 <;> decide +kernel

#print axioms lift59

end ThreeCubesResearch.BinaryFamily.Rotate
