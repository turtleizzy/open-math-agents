import Dec27TransferAdvance

/-! An integral path with small steps reaches a narrow region around zero. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {T m N : ℤ} {l : ℕ} {F : ℕ → Eis}

theorem long_path (ht : 1≤T) (hl : 24*(8*T+1)*T<(l:ℤ))
    (hm : 0<m) (hn : N<T^2*m^2) (h0 : 0<ell (F 0))
    (norm : ∀ j, (F j).norm=N) (edges : ∀ j, j<l → Edge (8*T+1) (F j) (F (j+1)))
    (big : ∀ j, j≤l → m ≤ |ell (F j)|) : False := by
  have hc : 1≤8*T+1 := by omega
  have pos (j : ℕ) (le : j≤l) : 0<ell (F j) := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      apply (edges j le).positive ht (ih (by omega))
      rw [norm]
      apply hn.trans_le
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
      exact sq_le_sq.mpr (by rw [abs_of_pos hm];exact big j (by omega))
  have dis (j : ℕ) (le : j≤l) :
      (j:ℤ)*m≤6*(8*T+1)*(gap (F j)-gap (F 0)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have w := big j (by omega)
      rw [abs_of_pos (pos j (by omega))] at w
      have he := (edges j le).advance hc (pos j (by omega)) (pos (j+1) le)
      push_cast
      linarith [ih (by omega)]
  have lb (j : ℕ) : |gap (F j)| < 2*T*m := by
    have hh := gap_bound (F j)
    rw [norm] at hh
    have h2 : gap (F j)^2 < (2*T*m)^2 := by linarith
    simpa only [abs_of_pos (by positivity : 0<2*T*m)] using sq_lt_sq.mp h2
  have lt : gap (F l)-gap (F 0)<4*T*m := by
    linarith [(abs_lt.mp (lb 0)).1,(abs_lt.mp (lb l)).2]
  linarith [dis l le_rfl,mul_lt_mul_of_pos_left lt (show 0<6*(8*T+1) by omega),
    mul_lt_mul_of_pos_right hl hm]

theorem path_near (ht : 1≤T) (hl : 24*(8*T+1)*T<(l:ℤ))
    (norm : ∀ j, (F j).norm=N) (edges : ∀ j, j<l → Edge (8*T+1) (F j) (F (j+1))) :
    ∃ j : ℕ, j≤l ∧ T^2*ell (F j)^2≤N := by
  obtain ⟨i,hi,w⟩ := Finset.exists_min_image (Finset.range (l+1)) (fun j => |ell (F j)|)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hi
  refine ⟨i,by omega,?_⟩
  by_contra! h
  let m := |ell (F i)|
  have hm : 0<m := by
    apply abs_pos.mpr
    intro he
    have h0 := norm_nonneg (F i)
    rw [norm] at h0
    rw [he] at h
    norm_num at h
    omega
  have hn : N<T^2*m^2 := by simpa [m] using h
  have big (j : ℕ) (hj : j≤l) : m ≤ |ell (F j)| :=
    w j (Finset.mem_range.mpr (by omega))
  rcases lt_or_ge 0 (ell (F 0)) with ha|ha
  · exact long_path ht hl hm hn ha norm edges big
  have h0 := hm.trans_le (big 0 (Nat.zero_le _))
  rw [abs_of_nonpos ha] at h0
  have e (j : ℕ) : ell (-F j) = -ell (F j) := by simp [ell];ring
  refine long_path (F:=fun j => -F j) ht hl hm hn ?_ ?_ ?_ ?_
  · simpa only [e] using h0
  · intro j
    simpa using norm j
  · intro j hj
    simpa using (edges j hj).mul (-1)
  · intro j hj
    simpa only [e,abs_neg] using big j hj

#print axioms path_near

end ThreeCubesResearch.ResidualTransfer
