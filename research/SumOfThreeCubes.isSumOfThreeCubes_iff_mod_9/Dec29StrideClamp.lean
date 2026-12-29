import Dec29StridePath

/-! A fixed transverse coordinate through a run of collinear steps. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {J i j k L : ℕ} {n : ℤ} {a b v u : Vec}

theorem last_before {P : ℕ → Prop} (lt : j< k) (existsAt : P j) :
    ∃ l, j ≤ l ∧ l < k ∧ P l ∧ ∀ t, l < t → t < k → ¬P t := by
  classical
  let l := Nat.findGreatest P (k-1)
  have h : l ≤ k-1 := Nat.findGreatest_le _
  exact ⟨l,Nat.le_findGreatest (by omega) existsAt,by omega,
    Nat.findGreatest_spec (by omega) existsAt,
    fun _ ht u => Nat.findGreatest_is_greatest ht (by omega)⟩

theorem cross_swap (a b : Vec) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem det_dependent (z : cross v b=0) (a : Vec) : det a b v=0 := by
  rw [show det a b v= -dot (cross v b) a by simp [det,cross,dot];ring,z]
  simp [dot]

theorem cross_ne_right (h : cross a b≠0) : b≠0 := by
  rintro rfl
  apply h
  ext i
  fin_cases i <;> simp [cross]

theorem Ready.parallel (w : Ready s n J) (hj : J≤ j) (lt : j< k) (nz : s.step j≠0)
    (par : ∀ t, j≤ t → t< k → cross (s.step t) b=0) :
    Deep (k/16) (polar b (s.T k)) := by
  obtain ⟨l,jl,lk,d,e⟩ := last_before (P:= fun i => s.step i ≠0) lt nz
  have h := w.gap (hj.trans jl) lk (fun t a g => not_not.mp (e t a g))
  exact (w.tangent _ (hj.trans jl) _ lk.le).parallel (par _ jl lk) d
    (w.short _ (hj.trans jl)) (by omega)

theorem Path.coordinates (s : Path) (L : ℕ) (h : L≤ j) (e : j≤ k)
    (onP : ∀ t, L≤ t → t< j → det a b (s.step t)=0)
    (par : ∀ t, j≤ t → t< k → cross (s.step t) b=0) (i : Fin 3) :
    (cross a b i) • s.T k =
      (cross a b i) • s.T L + (cross (s.T j-s.T L) b i) • a +
        (cross a (s.T k-s.T L) i) • b := by
  have d : det a b (s.T k-s.T L)=0 := by
    rw [det_sub,sub_eq_zero]
    refine s.in_plane (h.trans e) ?_
    intro t lt tk
    rcases lt_or_ge t j with g|g
    · exact onP _ lt g
    · exact det_dependent (par _ g tk) _
  have g := decomposition d i
  rw [smul_sub,s.fixed _ e par] at g
  rw [sub_eq_iff_eq_add.mp g]
  abel

#print axioms Ready.parallel
#print axioms Path.coordinates

end ThreeCubesResearch.Stride
