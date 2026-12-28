import Dec28SpinNorm

/-! The index of a cyclic frame changes by a cubic norm. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

def shift (n : ℤ) : Mat := !![0,0,n;1,0,0;0,1,0]

def frame (V : Mat) (u : Col) : Mat :=
  of fun i j => ![u,V *ᵥ u,V *ᵥ (V *ᵥ u)] j i

theorem shift_det (n : ℤ) (v : Col) :
    (frame (shift n) v).det = N n ⟨v 0,v 1,v 2⟩ := by
  simp [frame,shift,det_fin_three,dotProduct,Fin.sum_univ_three,N]
  ring

theorem intertwine {n : ℤ} {V : Mat} (hv : V^3 = n • (1 : Mat)) (u : Col) :
    V * frame V u = frame V u * shift n := by
  have h : V *ᵥ (V *ᵥ (V *ᵥ u)) = n • u := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_two, ← pow_succ, hv, smul_mulVec, one_mulVec]
  ext i j
  fin_cases j
  · change (V *ᵥ u) i = (frame V u * shift n) i 0
    simp [mul_apply, Fin.sum_univ_three, frame, shift]
  · change (V *ᵥ (V *ᵥ u)) i = (frame V u * shift n) i 1
    simp [mul_apply, Fin.sum_univ_three, frame, shift]
  · change (V *ᵥ (V *ᵥ (V *ᵥ u))) i = (frame V u * shift n) i 2
    rw [h]
    simp [mul_apply, Fin.sum_univ_three, frame, shift, _root_.mul_comm]

theorem transport {V T U : Mat} (he : V*T=T*U) (v : Col) :
    frame V (T *ᵥ v) = T * frame U v := by
  have eq (w : Col) : V *ᵥ (T *ᵥ w) = T *ᵥ (U *ᵥ w) := by
    rw [mulVec_mulVec,he, ← mulVec_mulVec]
  ext i j
  fin_cases j
  · rfl
  · exact congrFun (eq v) i
  · exact congrFun ((congrArg V.mulVec (eq v)).trans (eq (U *ᵥ v))) i

theorem scale_frame (V : Mat) (d : ℤ) (u : Col) :
    frame V (d • u) = d • frame V u := by
  ext i j
  fin_cases j
  · rfl
  · exact congrFun (mulVec_smul V d u) i
  · exact congrFun ((congrArg V.mulVec (mulVec_smul V d u)).trans (mulVec_smul V d _)) i

theorem nonzero_norm {n : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    {v : Col} (hv : v ≠ 0) : N n ⟨v 0,v 1,v 2⟩ ≠ 0 := by
  let z : Vec EisensteinResidual.Eis := ⟨v 0,v 1,v 2⟩
  have hz : z.r ≠ 0 ∨ z.s ≠ 0 ∨ z.t ≠ 0 := by
    by_contra! h
    simp [z] at h
    apply hv
    ext i
    fin_cases i <;> simp [h]
  have he : N (n:EisensteinResidual.Eis) z =
      ((N n ⟨v 0,v 1,v 2⟩ : ℤ) : EisensteinResidual.Eis) := by
    simp [z,N]
  intro h
  apply nonvanishing hn hz
  rw [he,h,Int.cast_zero]

theorem index_eq {V T U : Mat} (he : V*T=T*U) (hd : T.det ≠ 0) (u : Col) :
    T.det^2*(frame V u).det = (frame U (T.adjugate *ᵥ u)).det := by
  have h := congrArg Matrix.det (transport he (T.adjugate *ᵥ u))
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, scale_frame, det_smul,
    Fintype.card_fin, det_mul] at h
  apply mul_left_cancel₀ hd
  convert h using 1
  ring

end ThreeCubesResearch.Spin
