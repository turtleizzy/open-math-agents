import Dec30LCRoom

/-! The exact counting bounds for a step from m to twice m. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

theorem credit_ok (g : 65536 ≤ m) :
    2^pool m ≤ credit m*(gate m+1-15*width m) := by
  obtain ⟨_,a,w⟩ := large_enough g
  rw [(counts g).2.1,credit,pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem debit_ok (g : 65536 ≤ m) :
    debit m*(gate m+(width m-1)) ≤ 2*eighth m+1-(width m-1) := by
  obtain ⟨l,a,w⟩ := large_enough g
  calc
    _ ≤ debit m*(2*gate m) := Nat.mul_le_mul_left _ (by omega)
    _ = eighth m := by rw [←mul_assoc,mul_comm (debit m) 2,(counts g).2.2]
    _ ≤ _ := by omega

def clipped (n : ℤ) (T : ℕ → Vec) (m q : ℕ) :=
  loadAt n T (2^height m) q

theorem scale_step (row : Row n T) (bp : 0 < b) (g : Band S (width m))
    (d : S.card = 2^pool m) (p : 65536 ≤ m) :
    ∃ u v z : ℕ, (activeTests n T b (height m) S).card = u+v+z ∧
      2^eighth m*u ≤ S.powerset.card ∧
      v ≤ (activeTests n T b (height (2*m)) S).card * credit m^(15*width m) ∧
      debit m^(width m-1)*z ≤ ∑ I ∈ S.powerset, clipped n T m (modAt b I) := by
  obtain ⟨l,a,w⟩ := large_enough p
  have c := d.trans (counts p).1
  rw [←gain_add m]
  exact cube_step (R:=gate m) row bp g c (by omega)
    (by rw [d];exact credit_ok p) (back_ok m) (by omega)
    (debit_ok p) (budget_clip p) (by omega)

#print axioms scale_step

end
end ThreeCubesResearch.LC
