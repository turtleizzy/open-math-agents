import Dec29FXMeshLevel

/-! Cross products and projective divisibility on the two lattices. -/
namespace ThreeCubesResearch.QC

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

namespace Draw

variable {q : ℕ} {a b D H L : ℤ} {u v n : Vec}

def Wide (q : ℕ) (a b D : ℤ) : Prop :=
  ∀ v, line q a b v → v ≠ 0 → D ≤ sz v

def Least (q : ℕ) (a b : ℤ) (u : Vec) : Prop :=
  ortho q a b u ∧ u ≠ 0 ∧ ∀ v, ortho q a b v → v ≠ 0 → sz u ≤ sz v

theorem cross_mem (hu : ortho q a b u) (hv : ortho q a b v) :
    line q a b (cross u v) := by
  have mul (i : Fin 3) := dvd_sub
    (dvd_mul_of_dvd_left (show (q:ℤ) ∣ dot u (dir a b) from hu) (v i))
    (dvd_mul_of_dvd_left (show (q:ℤ) ∣ dot v (dir a b) from hv) (u i))
  rw [line_iff]
  constructor
  · rw [show cross u v 0 - a * cross u v 2 =
      -(dot u (dir a b) * v 1 - dot v (dir a b) * u 1) by simp [dot,dir,cross]; ring]
    exact dvd_neg.mpr (mul 1)
  · rw [show cross u v 1 - b * cross u v 2 =
      dot u (dir a b) * v 0 - dot v (dir a b) * u 0 by simp [dot,dir,cross]; ring]
    exact mul 0

theorem cross_identity (u v n : Vec) :
    cross n (cross u v) = dot n v • u - dot n u • v := by
  ext i
  fin_cases i <;> simp [dot,cross] <;> ring

theorem collinear (h : cross u v = 0) (i j : Fin 3) :
    u i * v j = u j * v i := by
  have t := congrFun (cross_identity u v (Pi.single i 1)) j
  rw [h] at t
  fin_cases i <;> fin_cases j <;> simp [dot,cross] at t ⊢ <;> linarith

theorem same_max (h : cross u v = 0) (hu : u ≠ 0) {i : Fin 3} (hi : |u i| = sz u) :
    sz v ≤ |v i| := by
  refine bound fun j => le_of_mul_le_mul_left ?_ (sz_pos hu)
  calc
    _ = |u j| * |v i| := by rw [←hi, ←abs_mul, collinear h i j, abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (coord _ _) (abs_nonneg _)

theorem Least.indep (l : Least q a b u) (o : ortho q a b v) (nv : v ≠ 0)
    {i : Fin 3} (hi : |u i| = sz u) (sm : |v i| < sz u) :
    cross u v ≠ 0 := fun h =>
  sm.not_ge ((l.2.2 _ o nv).trans (same_max h l.2.1 hi))

theorem least_exists (hq : 0 < q) (a b : ℤ) : ∃ u, Least q a b u := by
  classical
  let P (k : ℕ) := ∃ v : Vec, ortho q a b v ∧ v ≠ 0 ∧ sz v = k
  have ex : ∃ k, P k := by
    refine ⟨q,![(q:ℤ),0,0], ?_, ?_, ?_⟩
    · simp [ortho,dot,dir]
    · intro h
      have j := congrFun h 0
      simp at j
      omega
    · simp [sz]
  obtain ⟨u,hu,h,e⟩ := Nat.find_spec ex
  refine ⟨u,hu,h,fun v hv nv => ?_⟩
  have s := sz_nonneg v
  have z : P (sz v).toNat := ⟨v,hv,nv,by omega⟩
  have j := Nat.find_min' ex z
  omega

#print axioms Least.indep
#print axioms least_exists

end Draw

end ThreeCubesResearch.QC
