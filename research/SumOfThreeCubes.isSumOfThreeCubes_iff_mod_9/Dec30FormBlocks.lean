import Dec30FormNorm

/-! Sparse block presentations of the two products with the adjugate. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 800000

def piece (T : I → M ℤ) (i : I) := (T 0).adjugate * T i

theorem exch {T : I → M ℤ} (hs : Symmetric T) (i j k : I) :
    piece T i j k = piece T k j i := by
  simp only [piece,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [hs.swap i l k,hs.symm l i k,hs.swap l k i]

theorem first_col {T : I → M ℤ} (hs : Symmetric T) (i j : I) :
    piece T i j 0 = if j=i then (T 0).det else 0 := by
  rw [exch hs]
  simp [piece,Matrix.adjugate_mul,Matrix.one_apply]

theorem block_left {T : I → M ℤ} (hs : Symmetric T) :
    piece T 1 = blockL (T 0).det (piece T 1 0 1) (piece T 1 0 2)
      (piece T 1 1 1) (piece T 1 1 2) (piece T 1 2 1) (piece T 1 2 2) := by
  ext i j
  fin_cases j
  · fin_cases i <;> simp [blockL,first_col hs]
  all_goals fin_cases i <;> rfl

theorem block_right {T : I → M ℤ} (hs : Symmetric T) :
    piece T 2 = blockR (T 0).det (piece T 1 0 2) (piece T 2 0 2)
      (piece T 1 1 2) (piece T 2 1 2) (piece T 1 2 2) (piece T 2 2 2) := by
  ext i j
  fin_cases j
  · fin_cases i <;> simp [blockR,first_col hs]
  · fin_cases i <;> exact exch hs 2 _ 1
  · fin_cases i <;> rfl

def discT (T : I → M ℤ) : ℤ :=
  discr (piece T 1 2 1) (2*piece T 1 2 2-piece T 1 1 1)
    (piece T 2 2 2-2*piece T 1 1 2) (piece T 2 1 2)

theorem factored {T : I → M ℤ} (hs : Symmetric T)
    (hc : Commute (piece T 1) (piece T 2)) (v : V ℤ) :
    (T 0).det^2*(combine T v).det =
      prodForm (piece T 1 2 1) (2*piece T 1 2 2-piece T 1 1 1)
        (piece T 2 2 2-2*piece T 1 1 2) (piece T 2 1 2)
        ((T 0).det*v 0+piece T 1 2 2*v 1+piece T 1 1 2*v 2) (v 1) (v 2) := by
  have he : (T 0).det^2=(T 0).adjugate.det := by
    rw [Matrix.det_adjugate]
    rfl
  rw [he,← Matrix.det_mul]
  simp only [combine,mul_add,Matrix.mul_smul,Matrix.adjugate_mul]
  change (v 0 • ((T 0).det • (1 : M ℤ)) + v 1 • piece T 1 + v 2 • piece T 2).det = _
  rw [block_left hs,block_right hs] at hc
  conv_lhs => rw [block_left hs,block_right hs]
  exact det_norm _ _ _ _ _ _ _ _ _ _ _ _ _ hc

#print axioms factored

end ThreeCubesResearch.Form
