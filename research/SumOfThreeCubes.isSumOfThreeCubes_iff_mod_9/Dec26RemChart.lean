import Dec26RemOptimal

/-! Integral branch interpolation with a quartic residual. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial SumOfThreeCubes

variable {n s : ℤ} {D Z R : ℤ[X]}

def Chart (n : ℤ) (D Z R : ℤ[X]) : Prop :=
  D.natDegree≤3 ∧ Z.natDegree≤2 ∧ 2∣D.eval 0 ∧ R.natDegree≤4 ∧
    3*X*D^2+4*Z^3=(X^3-C (4*n))*(R-1)

theorem cancel_constant {F B : ℤ[X]} (hf : F.Monic) (h : F∣46656*B) : F∣B := by
  let f := Int.castRingHom ℚ
  apply (Polynomial.map_dvd_map f (by exact Int.cast_injective) hf).mp
  have hh := Polynomial.map_dvd f h
  rw [Polynomial.map_mul,Polynomial.map_ofNat] at hh
  apply dvd_trans hh
  refine ⟨C (1/46656:ℚ),?_⟩
  rw [mul_comm (46656:ℚ[X]),mul_assoc,
    show (46656:ℚ[X])=C (46656:ℚ) by simp [map_ofNat],←map_mul]
  norm_num

theorem chart_exists (hd : D.natDegree≤3) (hz : Z.natDegree≤2)
    (hp : 2∣D.eval 0) (h : X^3-C (4*n) ∣ 3*X*D^2+4*Z^3) :
    ∃ R, Chart n D Z R := by
  obtain ⟨B,hB⟩ := h
  have hb : B.natDegree≤4 := by
    by_cases h0 : B=0
    · simp [h0]
    have hh : (3*X*D^2+4*Z^3).natDegree≤7 := by
      compute_degree!
      omega
    rw [hB,natDegree_mul (monic_X_pow_sub_C _ (by decide)).ne_zero h0,natDegree_X_pow_sub_C] at hh
    omega
  refine ⟨B+1,hd,hz,hp,?_,by simpa using hB⟩
  exact (natDegree_add_le _ _).trans (max_le hb (by simp))

theorem chart_output (hh : Chart n D Z R) (hr : R.eval s=0) :
    ∃ x : ℤ, n=x^3+(s-x)^3+(Z.eval s)^3 ∧ D.eval s=2*x-s := by
  obtain ⟨_,_,hp,_,he⟩ := hh
  have e := congrArg (fun p : ℤ[X] => p.eval s) he
  simp only [eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat,eval_one,hr] at e
  have h : 2∣s+D.eval s := by
    by_cases hs : 2∣s
    · have hw := sub_dvd_eval_sub s 0 D
      rw [sub_zero] at hw
      exact dvd_add hs (by have := hs.trans hw; omega)
    have h' : 2∣s^2+3*(D.eval s)^2 := by
      apply (Int.prime_two.coprime_iff_not_dvd.mpr hs).dvd_of_dvd_mul_left
      exact ⟨2*(n-(Z.eval s)^3),by linear_combination e⟩
    obtain ⟨u,hu⟩ := Int.two_dvd_mul_add_one s
    obtain ⟨v,hv⟩ := Int.two_dvd_mul_add_one (D.eval s)
    have pp : 2∣s^2+s := ⟨u,by linear_combination hu⟩
    have tt : 2∣(D.eval s)^2+D.eval s := ⟨v,by linear_combination hv⟩
    omega
  obtain ⟨x,hx⟩ := h
  have hd : D.eval s=2*x-s := by omega
  rw [hd] at e
  refine ⟨x,?_,hd⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -e

#print axioms chart_exists
#print axioms chart_output

end ThreeCubesResearch.CuspRem
