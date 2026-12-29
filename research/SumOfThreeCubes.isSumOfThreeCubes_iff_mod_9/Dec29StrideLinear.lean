import Dec29StrideClamp

/-! Alignment and change of generators in a plane. -/
namespace ThreeCubesResearch.Stride

variable {a b c v : Vec}

theorem swap_zero (h : cross a b=0) : cross b a=0 := by
  rw [cross_swap,h,neg_zero]

@[simp] theorem cross_id (a : Vec) : cross a a=0 := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

@[simp] theorem cross_zero (a : Vec) : cross 0 a=0 := by
  ext i
  fin_cases i <;> simp [cross]

theorem parallel_trans (h : cross a b=0) (g : cross c b=0) (nb : b≠0) : cross a c=0 := by
  obtain ⟨i,hi⟩ := exists_coord nb
  have h' : b i • a = a i • b := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination -cross_coord h i j
  have d : b i • cross a c=0 := by
    rw [←cross_smul,h',cross_smul,swap_zero g,smul_zero]
  exact (smul_eq_zero.mp d).resolve_left hi

theorem det_transfer {u w : Vec} (ne : cross a b≠0)
    (pa : det u w a=0) (pb : det u w b=0) (q : det a b v=0) :
    det u w v=0 := by
  obtain ⟨i,hi⟩ := exists_coord ne
  have h (x y : Vec) (s t : ℤ) :
      det u w (s • x+t • y)=s*det u w x+t*det u w y := by
    simp [det,dot];ring
  have e := congrArg (det u w) (decomposition q i)
  rw [h,pa,pb] at e
  apply mul_left_cancel₀ hi
  simp only [det,dot,Pi.smul_apply,smul_eq_mul] at e ⊢
  linear_combination e

theorem in_plane_left (a b : Vec) : det a b a=0 := by
  simp [det,dot,cross];ring

theorem in_plane_right (a b : Vec) : det a b b=0 := by
  simp [det,dot,cross];ring

theorem in_plane_parallel (h : cross c a=0) (b : Vec) : det a b c=0 := by
  rw [show det a b c=dot (cross c a) b by simp [det,cross,dot];ring,h]
  simp [dot]

#print axioms parallel_trans
#print axioms det_transfer

end ThreeCubesResearch.Stride
