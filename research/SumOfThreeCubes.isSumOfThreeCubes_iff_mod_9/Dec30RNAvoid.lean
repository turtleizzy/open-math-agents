import Dec30RNFactor

/-! Avoiding the union excludes every short nonzero vector on the tangent lattice. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

def free (q X : ℕ) (a b : ℤ) : Prop :=
  ∀ u : Vec, ortho q a b u → u ≠ 0 → (X:ℤ) < sz u

variable {X : ℕ}

theorem in_range (h : |(g:ℤ)*a| ≤ X) (gp : 0 < g) :
    a ∈ block (-(↑(X/g):ℤ)) (2*(X/g)+1) := by
  have e : |a| ≤ (↑(X/g):ℤ) := by
    rw [Int.natCast_ediv,Int.le_ediv_iff_mul_le (by positivity),mul_comm]
    rwa [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at h
  rw [block,mem_Ico]
  push_cast
  have f := abs_le.mp e
  omega

theorem avoids {x : K.Sample L} (hq : 0 < q) (out : x ∉ events w L q X) :
    free q X (w.u x) (w.v x) := by
  intro u t n
  by_contra! h
  have e : (q:ℤ) ∣ u 0*w.u x + u 1*w.v x + u 2 := by
    simpa [ortho,dir,dot] using t
  obtain ⟨g,gq,v,i,j,k,pr,a⟩ := extract hq e
  have gp := Nat.pos_of_dvd_of_pos gq hq
  have b (l : Fin 3) := (coord u l).trans h
  have small : g ≤ X := by
    by_contra! lt
    have c (l : Fin 3) (dv : (g:ℤ) ∣ u l) : u l = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by
        rw [Int.natAbs_natCast]
        rw [← Nat.cast_lt (α:=ℤ),Int.natCast_natAbs]
        exact lt_of_le_of_lt (b l) (Nat.cast_lt.mpr lt))
    apply n
    ext l
    apply c
    fin_cases l
    · exact ⟨_,i⟩
    · exact ⟨_,j⟩
    exact ⟨_,k⟩
  apply out
  refine member hq gq small (v:=v) ?_ pr a
  rw [region,mem_product,mem_product]
  exact ⟨in_range (i ▸ b 0) gp,in_range (j ▸ b 1) gp,in_range (k ▸ b 2) gp⟩

#print axioms avoids

end
end ThreeCubesResearch.RN
