import Dec30RNShift

/-! Every primitive linear test has a full set of disjoint shifted levels. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


def prim (d : ℕ) (v : Trip ℤ) : Prop :=
  ∃ r s : ℤ, v.1*r+v.2.1*s ≡ 1 [ZMOD (d:ℤ)]

def affine (w : K.Plan) (v : Trip ℤ) (x : K.Sample L) :=
  v.1*w.u x + v.2.1*w.v x + v.2.2

def hit (w : K.Plan) (L d : ℕ) (v : Trip ℤ) : Finset (K.Sample L) :=
  univ.filter fun x => (d:ℤ) ∣ affine w v x

theorem hit_mem {w : K.Plan} {v : Trip ℤ} {x : K.Sample L} :
    x ∈ hit w L d v ↔ (d:ℤ) ∣ affine w v x := by simp [hit]

theorem slide {w : K.Plan} {v : Trip ℤ} {x : K.Sample L}
    {r s : ℤ} (dl : d ∣ L) (h : v.1*r+v.2.1*s ≡ 1 [ZMOD (d:ℤ)])
    (hx : x ∈ hit w L d v) (j : Fin (K.S d)) :
    affine w v (move r s x j) ≡ (K.M:ℤ)*j.val [ZMOD (d:ℤ)] := by
  have e := Int.natCast_dvd_natCast.mpr dl
  have f (k : ℤ) (l : Fin L) (u : ℤ) :
      u+(K.M:ℤ)*(shift l (k*j.val)).val ≡
        u+(K.M:ℤ)*l.val+(K.M:ℤ)*k*j.val [ZMOD (d:ℤ)] := by
    rw [show u+(K.M:ℤ)*l.val+(K.M:ℤ)*k*j.val =
      u+(K.M:ℤ)*((l.val:ℤ)+k*j.val) by ring]
    exact (((shift_eq l (k*j.val)).of_dvd e).mul_left _).add_left _
  have a := (((f r x.2.1 (w.a x.1)).mul_left v.1).add
    ((f s x.2.2 (w.b x.1)).mul_left v.2.1)).add_right v.2.2
  have b : affine w v x ≡ 0 [ZMOD (d:ℤ)] := Int.modEq_zero_iff_dvd.mpr (hit_mem.mp hx)
  have c := b.add (h.mul_left ((K.M:ℤ)*j.val))
  simp only [mul_one,zero_add] at c
  apply a.trans
  convert c using 1
  simp [affine, Pack.Plan.u, Pack.Plan.v]
  ring

#print axioms slide

end
end ThreeCubesResearch.RN
