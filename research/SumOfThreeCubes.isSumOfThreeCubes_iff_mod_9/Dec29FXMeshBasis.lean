import Dec29StrideDet

/-! Reduction modulo three independent integer vectors, in the maximum norm. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride

def sz (x : Vec) := max |x 0| (max |x 1| |x 2|)

variable {u v w : Vec} {A B C R : ℤ}

theorem coord (x : Vec) (i : Fin 3) : |x i| ≤ sz x := by
  unfold sz
  fin_cases i <;> simp

theorem bound (e : ∀ i, |u i| ≤ R) : sz u ≤ R :=
  max_le (e 0) (max_le (e 1) (e 2))

theorem sz_nonneg (x : Vec) : 0 ≤ sz x :=
  (abs_nonneg _).trans (coord x 0)

theorem sz_pos (h : u ≠ 0) : 0 < sz u := by
  obtain ⟨i,hi⟩ := exists_coord h
  exact (abs_pos.mpr hi).trans_le (coord _ _)

theorem max_coord (v : Vec) : ∃ i, |v i| = sz v := by
  unfold sz
  rcases le_total |v 0| (max |v 1| |v 2|) with h|h
  · rw [max_eq_right h]
    rcases le_total |v 1| |v 2| with l|l
    · exact ⟨2,(max_eq_right l).symm⟩
    · exact ⟨1,(max_eq_left l).symm⟩
  · exact ⟨0,(max_eq_left h).symm⟩

theorem sc_sz (a : ℤ) (v : Vec) : sz (a • v) = |a| * sz v := by
  apply le_antisymm
  · apply bound
    intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (coord _ _) (abs_nonneg _)
  obtain ⟨i,h⟩ := max_coord v
  simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,h] using coord (a • v) i

theorem sub_sz (u v : Vec) : sz (u-v) ≤ sz u+sz v := by
  apply bound
  exact fun i => (abs_sub _ _).trans (add_le_add (coord u i) (coord v i))

theorem add_sz (u v : Vec) : sz (u+v) ≤ sz u+sz v := by
  apply bound
  exact fun i => (abs_add_le _ _).trans (add_le_add (coord u i) (coord v i))

theorem pair (u v : Vec) (i j : Fin 3) :
    |u i*v j| ≤ sz u * sz v := by
  rw [abs_mul]
  exact mul_le_mul (coord _ _) (coord _ _) (abs_nonneg _) (sz_nonneg _)

theorem cross_sz (u v : Vec) : sz (cross u v) ≤ 2*sz u*sz v := by
  apply bound
  intro i
  have e (j k : Fin 3) : |u j*v k-u k*v j| ≤ 2*sz u*sz v := by
    rw [mul_assoc, two_mul]
    exact (abs_sub _ _).trans (add_le_add (pair u v j k) (pair u v k j))
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

theorem det_sz (u v w : Vec) : |det u v w| ≤ 6*sz u*sz v*sz w := by
  have e (i : Fin 3) : |cross u v i*w i| ≤ 2*sz u*sz v*sz w :=
    (pair _ _ _ _).trans (mul_le_mul_of_nonneg_right (cross_sz u v) (sz_nonneg _))
  unfold det dot
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (e 2)).trans
  apply (add_le_add_left (add_le_add (e 0) (e 1)) _).trans
  exact le_of_eq (by ring)

theorem cramer (u v w x : Vec) (i : Fin 3) :
    det u v w * x i =
      det x v w * u i + det u x w * v i + det u v x * w i := by
  fin_cases i <;> simp [det,dot,cross] <;> ring

theorem reduce (u v w : Vec) (h : det u v w ≠ 0)
    (e : sz u ≤ R) (f : sz v ≤ R) (g : sz w ≤ R) (x : Vec) :
    ∃ a b c : ℤ, sz (x - (a • u + b • v + c • w)) ≤ 3*R := by
  let d := det u v w
  have nd : d ≠ 0 := h
  have p : 0 ≤ R := (sz_nonneg _).trans e
  have rem (a : ℤ) {z : Vec} (l : sz z ≤ R) (i : Fin 3) :
      |(a%d)*z i| ≤ |d| * R := by
    rw [abs_mul,abs_of_nonneg (Int.emod_nonneg _ nd)]
    exact mul_le_mul (Int.emod_lt_abs _ nd).le ((coord _ _).trans l)
      (abs_nonneg _) (abs_nonneg _)
  refine ⟨det x v w/d,det u x w/d,det u v x/d,bound ?_⟩
  intro i
  apply le_of_mul_le_mul_left _ (abs_pos.mpr nd)
  rw [←abs_mul,Pi.sub_apply,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  rw [show d * (x i - (det x v w/d*u i+det u x w/d*v i+det u v x/d*w i)) =
      det x v w%d*u i+det u x w%d*v i+det u v x%d*w i by
    have h1 : d*x i=det x v w*u i+det u x w*v i+det u v x*w i := cramer _ _ _ _ _
    linear_combination h1 - u i * Int.emod_add_mul_ediv (det x v w) d -
      v i * Int.emod_add_mul_ediv (det u x w) d -
      w i * Int.emod_add_mul_ediv (det u v x) d]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (rem _ g i)).trans
  have s := add_le_add (rem (det x v w) e i) (rem (det u x w) f i)
  exact (add_le_add s le_rfl).trans (le_of_eq (by ring))

theorem cube_root (q : ℤ) (hq : 0 < q) :
    ∃ L : ℤ, 1 ≤ L ∧ q ≤ L^3 ∧ L^3 ≤ 8*q := by
  have ex : ∃ m : ℕ, q ≤ (m:ℤ)^3 := by
    refine ⟨q.natAbs,?_⟩
    rw [Int.natAbs_of_nonneg hq.le]
    exact le_self_pow₀ (by omega) (by decide)
  let m := Nat.find ex
  have lo : q ≤ (m:ℤ)^3 := Nat.find_spec ex
  have hm : m ≠ 0 := by
    intro h
    rw [h] at lo
    simp at lo
    omega
  refine ⟨m,by omega,lo,?_⟩
  have prev : ((m-1:ℕ):ℤ)^3 < q := lt_of_not_ge fun h =>
    (Nat.not_le.mpr (show m-1 < m by omega)) (Nat.find_min' ex h)
  by_cases eq : m=1
  · rw [eq]
    norm_num
    omega
  have d : (m:ℤ) ≤ 2*((m-1:ℕ):ℤ) := by omega
  have h := pow_le_pow_left₀ (show (0:ℤ) ≤ m by omega) d 3
  linarith

#print axioms reduce
#print axioms cube_root

end ThreeCubesResearch.FX.Mesh
