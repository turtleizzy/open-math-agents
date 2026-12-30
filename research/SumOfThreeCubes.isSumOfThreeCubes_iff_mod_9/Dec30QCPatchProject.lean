import Dec30QCPatchPigeon

/-! The projected width of a nonzero normal component is at most a constant times the square root of the normal height times the modulus. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

open Finset

theorem width {i : ℕ} (pc : 0 < C) (pl : 0 < L) (le : L ≤ Q)
    (a : i ∈ ramp (4*C^2*Q) L) (t : ℤ) :
    |(L:ℤ)^2*(t/L^2+i)-t| ≤ 5*(C:ℤ)^2*L*Q := by
  have d := ramp_le pl a
  have m : (i:ℤ)*L ≤ 4*(C:ℤ)^2*Q := by exact_mod_cast d
  have m' := mul_le_mul_of_nonneg_right m (Int.natCast_nonneg L)
  have p : 0 < (L:ℤ)^2 := by positivity
  have w := Int.emod_lt_of_pos t p
  have z := Int.emod_nonneg t p.ne'
  have h := Int.emod_add_mul_ediv t ((L:ℤ)^2)
  have l : (L:ℤ)^2 ≤ (C:ℤ)^2*L*Q := by
    rw [sq (L:ℤ)]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast pc))
  rw [abs_le]
  constructor
  · linarith only [w,h,l,sq_nonneg (L:ℤ),show 0 ≤ (L:ℤ)^2*i by positivity]
  · linarith only [z,h,m',show 0 ≤ (C:ℤ)^2*L*Q by positivity]

variable {l m : Quad}

theorem point_gap (pc : 0 < C) (pl : 0 < L) (le : L ≤ Q) (eq : A 0^2=(L:ℤ)^2)
    (a : l ∈ prism C L Q) (i : Fin 3) :
    |gap A (point A l) i| ≤ 5*(C:ℤ)^2*L*Q := by
  fin_cases i
  · simp [gap,mul_comm]
    positivity
  · unfold gap
    rw [eq]
    simpa [point,eq] using width pc pl le (mem_product.mp (mem_product.mp a).2).1 (l.1.1*A 1^2)
  · unfold gap
    rw [eq]
    simpa [point,eq] using width pc pl le (mem_product.mp (mem_product.mp a).2).2 (l.1.1*A 2^2)

structure Projected (A U v : Vec) (C L Q : ℕ) : Prop where
  line : Seven.parallel (Q^2) v U
  off : ∃ i, gap A v i ≠ 0
  bound : ∀ i, |gap A v i| ≤ 10*(C:ℤ)^2*L*Q

theorem project (h : Pole n D A U p (Q^2)) (pc : n.natAbs=C) (pl : 0 < L)
    (le : L ≤ Q) (eq : A 0^2=(L:ℤ)^2) : ∃ v, Projected A U v C L Q := by
  have pc0 : 0 < C := pc ▸ Int.natAbs_pos.mpr h.nn
  obtain ⟨l,a,m,b,ne,line⟩ := pigeon h pc pl
  have bd (w : Quad) (v : w ∈ prism C L Q) :
      2*n^2*(w.1.1:ℤ) ≤ A 0^2*(↑(Q^2:ℕ):ℤ) := by
    have k : w.1.1*(2*C^2) ≤ L^2*Q^2 :=
      ramp_le (by positivity) (mem_product.mp (mem_product.mp v).1).1
    rw [eq,← sq_abs n,← Int.natCast_natAbs n,pc,mul_comm _ (w.1.1:ℤ)]
    exact_mod_cast k
  have length : 2*n^2*|(point A l-point A m) 0| ≤ A 0^2*(↑(Q^2:ℕ):ℤ) := by
    change 2*n^2*|(l.1.1:ℤ)-m.1.1| ≤ _
    apply (mul_le_mul_of_nonneg_left
      (show |(l.1.1:ℤ)-m.1.1| ≤ max (l.1.1:ℤ) m.1.1 from abs_le.mpr (by omega))
        (by positivity : 0 ≤ 2*n^2)).trans
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le (bd _ a) (bd _ b)
  refine ⟨_,line,h.nonzero line ne length,?_⟩
  intro i
  rw [show gap A (point A l-point A m) i =
    gap A (point A l) i-gap A (point A m) i by simp [gap];ring]
  apply (abs_sub _ _).trans
  linarith only [point_gap pc0 pl le eq a i,point_gap pc0 pl le eq b i]

#print axioms project

end
end Patch

end ThreeCubesResearch.QC
