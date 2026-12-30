import Dec30QCPatchPole

/-! Counting integral points in a thin prism along the center normal, with one residue parameter. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

open Finset

abbrev Quad := (ℕ × ℕ) × ℕ × ℕ

def ramp (a b : ℕ) := range (a/b+1)

def prism (C L Q : ℕ) : Finset Quad :=
  (ramp (L^2*Q^2) (2*C^2) ×ˢ ramp (Q^2) (2*C)) ×ˢ
    ramp (4*C^2*Q) L ×ˢ ramp (4*C^2*Q) L

def cubeBox (Q : ℕ) := ((Ico (0:ℤ) (↑(Q^2:ℕ):ℤ)) ×ˢ
  (Ico (0:ℤ) (↑(Q^2:ℕ):ℤ)) ×ˢ (Ico (0:ℤ) (↑(Q^2:ℕ):ℤ)) : Finset (ℤ × ℤ × ℤ))

theorem ramp_card {a b : ℕ} (pb : 0 < b) : a < (ramp a b).card*b := by
  rw [ramp,card_range]
  exact (Nat.div_lt_iff_lt_mul pb).mp (Nat.lt_succ_self _)

theorem ramp_le {a b j : ℕ} (pb : 0 < b) (v : j ∈ ramp a b) : j*b ≤ a :=
  (Nat.le_div_iff_mul_le pb).mp (Nat.le_of_lt_succ (mem_range.mp v))

theorem prism_count (pc : 0 < C) (pl : 0 < L) (pq : 0 < Q) :
    (cubeBox Q).card < (prism C L Q).card := by
  have ht := ramp_card (a:=Q^2) (by positivity : 0 < 2*C)
  have hx := ramp_card (a:=L^2*Q^2) (by positivity : 0 < 2*C^2)
  have hy := ramp_card (a:=4*C^2*Q) pl
  have h : (L^2*Q^2*Q^2)*((4*C^2*Q)*(4*C^2*Q)) <
      ((ramp (L^2*Q^2) (2*C^2)).card*(2*C^2)*((ramp (Q^2) (2*C)).card*(2*C)))*
      ((ramp (4*C^2*Q) L).card*L*((ramp (4*C^2*Q) L).card*L)) := by
    gcongr
  unfold cubeBox prism
  rw [card_product,card_product,Int.card_Ico,sub_zero,Int.toNat_natCast,
    card_product,card_product,card_product]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (4*C^3*L^2))
  have h1 := Nat.le_mul_of_pos_left (Q^2*(Q^2*Q^2)*(4*C^3*L^2)) (by positivity : 0 < 4*C)
  exact (h1.trans_eq (by ring : _ = L^2*Q^2*Q^2*(4*C^2*Q*(4*C^2*Q)))).trans_lt
    (h.trans_eq (by ring))

#print axioms prism_count

end
end Patch

end ThreeCubesResearch.QC
