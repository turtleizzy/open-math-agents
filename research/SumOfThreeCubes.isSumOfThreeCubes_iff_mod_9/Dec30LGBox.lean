import Dec30LGProject

/-! Weighted boxes of coefficients for three vectors in one plane. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

abbrev Index := ℤ × ℤ × ℤ
def box (H B : ℤ) : Finset Index :=
  Icc 0 (200*B*H) ×ˢ Icc 0 (200*B) ×ˢ Icc 0 (200*H)

def field (H B : ℤ) : Finset (ℤ × ℤ) :=
  Icc (-2*(600*B*H)) (2*(600*B*H)) ×ˢ Icc (-2*(600*B*H)) (2*(600*B*H))

theorem box_large (h : 1 ≤ H) (p : 1 ≤ B) :
    (field H B).card < (box H B).card := by
  have b : 1 ≤ B*H := one_le_mul_of_one_le_of_one_le p h
  apply Int.ofNat_lt.mp
  simp only [field,box,card_product,Nat.cast_mul]
  rw [Int.card_Icc_of_le _ _ (by linarith),Int.card_Icc_of_le _ _ (by linarith),
    Int.card_Icc_of_le _ _ (by linarith),Int.card_Icc_of_le _ _ (by linarith)]
  have a : 1 ≤ (B*H)^2 := one_le_pow₀ b
  have t : B*H ≤ (B*H)^2 := by nlinarith only [b,sq_nonneg (B*H-1)]
  have c : 0 < B^2*H := by
    have : 0 < B := by omega
    have : 0 < H := by omega
    positivity
  have d : 0 < B*H^2 := by
    have : 0 < B := by omega
    have : 0 < H := by omega
    positivity
  linarith only [h,p,b,a,t,c,d]

def total (V W U : Vec) (x : Index) : Vec := x.1 • V+x.2.1 • W+x.2.2 • U

theorem total_le (l : sz V ≤ R) (m : sz W ≤ H*R) (k : sz U ≤ B*R)
    {x : Index} (e : x ∈ box H B) :
    sz (total V W U x) ≤ 600*B*H*R := by
  simp only [box,mem_product,mem_Icc] at e
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨u,v⟩⟩ := e
  apply (add_sz _ _).trans
  apply (add_le_add_left (add_sz _ _) _).trans
  rw [sc_sz,sc_sz,sc_sz,abs_of_nonneg a,abs_of_nonneg c,abs_of_nonneg u]
  have t := mul_le_mul b l (sz_nonneg _) (a.trans b)
  have z := mul_le_mul d m (sz_nonneg _) (c.trans d)
  have g := mul_le_mul v k (sz_nonneg _) (u.trans v)
  linarith only [t,z,g]

theorem total_plane (x : Index) (e : dot N V=0) (f : dot N W=0) (u : dot N U=0) :
    dot N (total V W U x)=0 := by
  simp only [total,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  linear_combination x.1*e+x.2.1*f+x.2.2*u

#print axioms box_large
#print axioms total_le

end
end ThreeCubesResearch.LG
