import Dec29StrideVector

/-! A short triple of tangent directions has zero determinant. -/
namespace ThreeCubesResearch.Stride

variable {a b c u v : Vec} {m n r k : ℕ}

theorem Deep.third_unit {x : ℤ} (h : Deep m (3*x)) : Deep m x := by
  have p : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
  exact (show IsCoprime ((2:ℤ)^m) 3 from p.pow_left).dvd_of_dvd_mul_left h

theorem det_criterion {N : ℤ} (ha : Width n a) (hb : Width n b) (hc : Width n c)
    (sn : Bits k N) (nz : N≠0) (thin : k+3*n+3 < r) (p : Deep r (cube v-N))
    (fa : Deep r (polar a v)) (fb : Deep r (polar b v)) (fc : Deep r (polar c v)) :
    det a b c=0 := by
  have d : Deep r (N*det a b c) := by
    rw [show N*det a b c =
      det v b c*polar a v+det a v c*polar b v+det a b v*polar c v-
      det a b c*(cube v-N) by simp [det,cross,dot,polar,cube];ring]
    exact (((fa.mul_left _).add (fb.mul_left _)).add (fc.mul_left _)).sub (p.mul_left _)
  exact (mul_eq_zero.mp ((sn.mul (ha.det hb hc)).zero d (by omega))).resolve_left nz

theorem coord_move (e : cross a b=0) (i : Fin 3) (u : Vec) :
    a i*polar b u = b i*polar a u := by
  unfold polar
  linear_combination (u 0)^2 * cross_coord e i 0+(u 1)^2 * cross_coord e i 1+
    (u 2)^2 * cross_coord e i 2

theorem exists_coord (ha : a≠0) : ∃ i, a i≠0 := by
  by_contra e
  push Not at e
  exact ha (funext e)

theorem Deep.parallel (d : Deep m (polar a u)) (e : cross a b=0)
    (nz : a≠0) (s : Width k a) (size : k+r ≤ m) : Deep r (polar b u) := by
  obtain ⟨i,hi⟩ := exists_coord nz
  have g := d.mul_left (b i)
  rw [←coord_move e] at g
  exact g.cancel (s i) hi size

theorem cross_add (a b c : Vec) : cross (a+b) c = cross a c+cross b c := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem cross_smul (s : ℤ) (a b : Vec) : cross (s • a) b = s • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem det_update (a b c v : Vec) (s : ℤ) :
    det a b (v+s • c)=det a b v+s*det a b c := by
  simp [det,dot];ring

theorem det_sub (a b c v : Vec) : det a b (v-c)=det a b v-det a b c := by
  simp [det,dot];ring

theorem det_add_first (b c a v : Vec) : det (a+v) b c=det a b c+det v b c := by
  rw [det,cross_add]
  simp [det,dot];ring

#print axioms det_criterion
#print axioms Deep.parallel

end ThreeCubesResearch.Stride
