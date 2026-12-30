import Dec29ICNHessianPrimitive
import Dec29ICNHessianProjective

/-! Integral diagonalization from a real unimodular splitting of the Hessian. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix

set_option maxHeartbeats 1800000

private theorem clear_den (A : M ℚ) :
    ∃ (B : M ℤ) (d : ℕ), d ≠ 0 ∧ ∀ i j, (B i j : ℚ)=(d:ℚ)*A i j := by
  let d := ∏ i, ∏ j, (A i j).den
  have hd : d ≠ 0 := by
    unfold d
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => (A i j).den_ne_zero
  have hh (i j : I) : (A i j).den ∣ d :=
    (Finset.dvd_prod_of_mem (fun k => (A i k).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun l => ∏ k, (A l k).den) (Finset.mem_univ i))
  choose c hc using hh
  refine ⟨Matrix.of (fun i j => (A i j).num * (c i j:ℤ)),d,hd,?_⟩
  intro i j
  rw [Matrix.of_apply,hc i j]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem integer_rows (L : M ℝ) (hd : |L.det|=1)
    (ht : prod3 (L.col 0) ≠ 0) (hp : ∀ v : V ℤ, ∃ m : ℤ, prod3 (L *ᵥ lift v) = m) :
    ∃ (B : M ℤ) (d : ℕ), d ≠ 0 ∧ ∀ i j, (B i j : ℝ)=(d:ℝ)*rowNormalize L i j := by
  obtain ⟨A,hA⟩ := rational_rows L hd ht hp
  obtain ⟨B,d,hd',hB⟩ := clear_den A
  refine ⟨B,d,hd',?_⟩
  intro i j
  rw [show rowNormalize L i j=(A i j:ℝ) from (hA i j).symm]
  exact_mod_cast hB i j

private theorem det_scale {B : M ℤ} {d : ℕ} {L : M ℝ}
    (h : ∀ i j, (B i j : ℝ)=(d:ℝ)*rowNormalize L i j) :
    (B.det:ℝ) = d^3 * (L.det/prod3 (L.col 0)) := by
  rw [← norm_det]
  simp only [det_fin_three,Int.cast_add,Int.cast_sub,Int.cast_mul,h]
  ring

private theorem prod_scale {B : M ℤ} {d : ℕ} {L : M ℝ}
    (h : ∀ i j, (B i j : ℝ)=(d:ℝ)*rowNormalize L i j) (v : V ℤ) :
    (iprod (B *ᵥ v):ℝ) = d^3 * (prod3 (L *ᵥ lift v)/prod3 (L.col 0)) := by
  rw [← norm_prod]
  simp only [iprod,prod3,Matrix.mulVec,vec3_dotProduct,Int.cast_add,Int.cast_mul,lift,h]
  ring

theorem mark_of_real {T : I → M ℤ} (L : M ℝ)
    (hd : |L.det|=1) (ht : (T 0).det ≠ 0)
    (hh : ∀ v : V ℤ, prod3 (L *ᵥ lift v)=((combine T v).det:ℝ)) :
    ∃ (s : ℤ) (B : M ℤ), IsUnit s ∧ Mark T s B ∧ B.det ≠ 0 := by
  have he : lift (e 0)=Pi.single 0 1 := by
    ext j
    simp [lift,e,Pi.single_apply]
  have hc : prod3 (L.col 0) ≠ 0 := by
    have h := hh (e 0)
    rw [he,mulVec_single_one] at h
    rw [h]
    simpa [combine,e] using ht
  obtain ⟨B,d,hd',hB⟩ := integer_rows L hd hc (fun v => ⟨_,hh v⟩)
  have hs : ∃ s : ℤ, IsUnit s ∧ (s:ℝ)=L.det := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with h|h
    · exact ⟨1,isUnit_one,by simp [h]⟩
    · exact ⟨-1,isUnit_one.neg,by simp [h]⟩
  obtain ⟨s,hu,hS⟩ := hs
  refine ⟨s,B,hu,?_,?_⟩
  · intro v
    apply Int.cast_injective (α:=ℝ)
    rw [prod_scale hB,hh,Int.cast_mul,Int.cast_mul,det_scale hB,hS]
    have hs' : L.det^2 = 1 := by rw [← sq_abs,hd]; norm_num
    linear_combination -(d:ℝ)^3 * ((combine T v).det:ℝ)/prod3 (L.col 0) * hs'
  · have h₁ : L.det ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
    have h₂ : (d:ℝ) ≠ 0 := by exact_mod_cast hd'
    have h₃ : (B.det:ℝ) ≠ 0 := by
      rw [det_scale hB]
      exact mul_ne_zero (pow_ne_zero _ h₂) (div_ne_zero h₁ hc)
    exact_mod_cast h₃

/-- The splitting is assumed only over the reals and the determinant polynomial is
tested only on the integer lattice. The pivot is the first slice. -/
theorem real_descent {T : I → M ℤ} (ht : Symmetric T) (L : M ℝ)
    (hd : |L.det|=1) (h₀ : (T 0).det ≠ 0)
    (hh : ∀ v : V ℤ, prod3 (L *ᵥ lift v)=((combine T v).det:ℝ)) :
    ∃ R : M ℤ, IsUnit R.det ∧ ∀ x : V ℤ, eval T x =
      (R *ᵥ x) 0 ^ 3 + (R *ᵥ x) 1 ^ 3 + (R *ᵥ x) 2 ^ 3 := by
  obtain ⟨s,B,hu,hm,hb⟩ := mark_of_real L hd h₀ hh
  exact from_mark ht hu hm hb

theorem pivot_cubes {T : I → M ℤ} (ht : Symmetric T) (L : M ℝ)
    (hd : |L.det|=1) (h₀ : (T 0).det ≠ 0)
    (hh : ∀ v : V ℤ, prod3 (L *ᵥ lift v)=((combine T v).det:ℝ)) :
    ∃ x y z : ℤ, x^3+y^3+z^3 = T 0 0 0 := by
  obtain ⟨R,_,he⟩ := real_descent ht L hd h₀ hh
  refine ⟨(R *ᵥ e 0) 0,(R *ᵥ e 0) 1,(R *ᵥ e 0) 2,?_⟩
  rw [← he]
  simp [eval,e,combine]

#print axioms mark_of_real
#print axioms real_descent
#print axioms pivot_cubes
end ThreeCubesResearch.ICN.Hessian
