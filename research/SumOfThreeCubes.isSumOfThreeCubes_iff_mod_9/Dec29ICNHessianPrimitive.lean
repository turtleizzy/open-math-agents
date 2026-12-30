import Dec29ICNHessianSplit

/-! Removing the common content of rational factors of a unimodular cubic. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix Polynomial

set_option maxHeartbeats 1800000

def iprod (v : V ℤ) := v 0*v 1*v 2

def Mark (T : I → M ℤ) (s : ℤ) (A : M ℤ) : Prop :=
  ∀ v : V ℤ, iprod (A *ᵥ v) = s*A.det*(combine T v).det

private noncomputable def rowPoly (A : M ℤ) (i : I) : ℤ[X] :=
  C (A i 0) + C (A i 1)*X + C (A i 2)*X^2

private noncomputable def curve (T : I → M ℤ) : M ℤ[X] :=
  Matrix.of fun i j => C (T 0 i j) + C (T 1 i j) * X + C (T 2 i j)*X^2

private theorem polynomial_mark {T : I → M ℤ} {s : ℤ} {A : M ℤ} (h : Mark T s A) :
    rowPoly A 0 * rowPoly A 1 * rowPoly A 2 = C (s*A.det) * (curve T).det := by
  apply Polynomial.funext
  intro t
  have he : (curve T).det.eval t = (combine T ![1,t,t^2]).det := by
    simp only [det_fin_three,curve,Matrix.of_apply,eval_mul,eval_add,eval_sub,eval_pow,
      eval_C,eval_X,combine,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simp [mul_comm]
  rw [eval_mul,eval_mul,eval_mul,eval_C,he,← h]
  simp only [iprod,Matrix.mulVec,vec3_dotProduct]
  simp [rowPoly]

private theorem row_divides (p : ℕ) [Fact p.Prime] (A : M ℤ) (i : I)
    (h : (rowPoly A i).map (Int.castRingHom (ZMod p))=0) :
    ∀ j, (p:ℤ) ∣ A i j := by
  have hh (k : ℕ) : (rowPoly A i).coeff k ≡ 0 [ZMOD (p:ℤ)] := by
    have ht := congrArg (fun f : (ZMod p)[X] => f.coeff k) h
    simp only [Polynomial.coeff_map,Int.coe_castRingHom,coeff_zero] at ht
    exact (Int.modEq_zero_iff_dvd).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht)
  intro j
  have he : (rowPoly A i).coeff j.val = A i j := by
    simp only [rowPoly,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
    fin_cases j <;> norm_num
    rfl
  rw [← he]
  exact Int.modEq_zero_iff_dvd.mp (hh _)

theorem common_row {T : I → M ℤ} {s : ℤ} {A : M ℤ} (h : Mark T s A)
    (p : ℕ) (hp : p.Prime) (hd : (p:ℤ) ∣ A.det) :
    ∃ i : I, ∀ j, (p:ℤ) ∣ A i j := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (A.det : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have he := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (polynomial_mark h)
  simp only [Polynomial.map_mul,Polynomial.map_C,Int.coe_castRingHom,Int.cast_mul,hz,mul_zero,
    map_zero,zero_mul,mul_eq_zero] at he
  rcases he with (h₀|h₁)|h₂
  · exact ⟨0,row_divides p A 0 h₀⟩
  · exact ⟨1,row_divides p A 1 h₁⟩
  · exact ⟨2,row_divides p A 2 h₂⟩

theorem scale_rows (d : V ℤ) (A : M ℤ) (v : V ℤ) :
    iprod ((diagonal d*A) *ᵥ v)=iprod d*iprod (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]
  simp only [iprod,Matrix.mulVec_diagonal]
  ring

private theorem reduce_row {T : I → M ℤ} {s : ℤ} {A : M ℤ} (h : Mark T s A)
    (ha : A.det ≠ 0) (p : ℕ) (hp : p.Prime) (hd : (p:ℤ) ∣ A.det) :
    ∃ B : M ℤ, Mark T s B ∧ B.det ≠ 0 ∧ B.det.natAbs < A.det.natAbs := by
  obtain ⟨i,hi⟩ := common_row h p hp hd
  choose c hc using hi
  let B : M ℤ := Matrix.of fun j k => if j=i then c k else A j k
  let d : V ℤ := fun j => if j=i then p else 1
  have hd' : iprod d=p := by
    have hi' : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    rcases hi' with rfl|rfl|rfl <;> simp [iprod,d]
  have he : A=diagonal d*B := by
    ext j k
    rw [Matrix.diagonal_mul]
    by_cases hij : j=i
    · subst j
      simp [d,B,hc]
    simp [d,B,hij]
  have ht : A.det=p*B.det := by
    calc
      _ = (diagonal d*B).det := congrArg Matrix.det he
      _ = _ := by rw [Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_three]; exact congrArg (·*B.det) hd'
  have hb : B.det ≠ 0 := by intro h₀; apply ha; rw [ht,h₀,mul_zero]
  refine ⟨B,?_,hb,?_⟩
  · intro v
    have hm := h v
    rw [ht] at hm
    conv_lhs at hm => rw [he,scale_rows,hd']
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination hm
  rw [ht,Int.natAbs_mul,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hb) hp.one_lt

theorem primitive {T : I → M ℤ} {s : ℤ} {A : M ℤ} (h : Mark T s A)
    (ha : A.det ≠ 0) : ∃ B : M ℤ, Mark T s B ∧ IsUnit B.det := by
  by_cases hu : IsUnit A.det
  · exact ⟨A,h,hu⟩
  have h₁ : A.det.natAbs ≠ 1 := by
    rw [Int.isUnit_iff] at hu
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
  have hd' : (p:ℤ) ∣ A.det := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  obtain ⟨B,hb,h₀,hlt⟩ := reduce_row h ha p hp hd'
  exact primitive hb h₀
termination_by A.det.natAbs

theorem from_mark {T : I → M ℤ} {s : ℤ} {A : M ℤ} (ht : Symmetric T)
    (hs : IsUnit s) (h : Mark T s A) (ha : A.det ≠ 0) :
    ∃ R : M ℤ, IsUnit R.det ∧ ∀ x : V ℤ, eval T x =
      (R *ᵥ x) 0 ^ 3 + (R *ᵥ x) 1 ^ 3 + (R *ᵥ x) 2 ^ 3 := by
  obtain ⟨B,hb,hu⟩ := primitive h ha
  let d : V ℤ := ![s * B.det,1,1]
  have hd : iprod d=s*B.det := by simp [iprod,d]
  apply split_cubes ht (diagonal d*B)
  · rw [Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_three,show d 0*d 1*d 2=s*B.det from hd]
    exact (hs.mul hu).mul hu
  intro x
  change _ = iprod _
  rw [scale_rows,hd,hb,← mul_assoc]
  have he : (s*B.det)*(s*B.det)=1 := by
    rcases Int.isUnit_iff.mp (hs.mul hu) with h|h <;> rw [h] <;> norm_num
  rw [he,one_mul]

#print axioms common_row
#print axioms scale_rows
#print axioms primitive
#print axioms from_mark
end ThreeCubesResearch.ICN.Hessian
