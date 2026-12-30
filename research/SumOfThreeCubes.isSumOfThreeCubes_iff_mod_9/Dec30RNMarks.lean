import Dec30RNSlide

/-! A primitive linear test fixes one incidence at every active prime. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

def mark (K : Pack A) (d : ℕ) (v : Trip ℤ) (i : K.P) (u : K.Choices i) :=
  if i.val ∣ d then test (v.1,v.2.1,v.2.2) u.val else 1

def marks (K : Pack A) (d : ℕ) (v : Trip ℤ) (x : K.Base) :=
  ∏ i : K.P, mark K d v i (x i)

theorem marks_nonneg (x : K.Base) : 0 ≤ marks K d v x := by
  apply prod_nonneg
  intro i _
  unfold mark test
  split_ifs <;> norm_num

theorem marks_one {x : K.Sample L} (h : x ∈ hit w L d v) :
    marks K d v x.1 = 1 := by
  apply prod_eq_one
  intro i _
  unfold mark
  split
  · next e =>
      have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (affine w v x) i.val).mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr e) (hit_mem.mp h))
      unfold affine at a
      push_cast at a
      rw [←w.lookup]
      exact if_pos a
  rfl

theorem regular_of (t : prim d v) (i : K.P) (h : i.val ∣ d) :
    regular (p:=i.val) (v.1,v.2.1,v.2.2) := by
  obtain ⟨r,s,b⟩ := t
  have a := (ZMod.intCast_eq_intCast_iff ..).mpr (b.of_dvd (Int.natCast_dvd_natCast.mpr h))
  push_cast at a
  simp only [regular]
  by_contra! c
  simp [c.1,c.2] at a

theorem local_mark (t : prim d v) (i : K.P) :
    (if i.val ∣ d then (i.val:ℝ) else 1) * (∑ u, mark K d v i u) =
      (Fintype.card (K.Choices i):ℝ) *
      (if i.val ∣ d then 1+coeff K i (v.1,v.2.1,v.2.2) else 1) := by
  by_cases e : i.val ∣ d
  · simp only [e,mark,if_true,Fintype.card_coe]
    rw [mul_comm ((K.Choices i).card:ℝ),coeff,
      mass_count (K.many i) _ (regular_of t i e)]
    rw [←sum_attach (K.Choices i)]
    rfl
  simp [e,mark]

#print axioms local_mark
#print axioms marks_one

end
end ThreeCubesResearch.RN
