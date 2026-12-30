import Dec30LadderDiv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Reading a rational polynomial pair from a column relation. -/
namespace ThreeCubesResearch.Ladder

open Polynomial Matrix

variable {t : ℕ} {d : Sample}

def scaled (C : ℤ) (d : Sample) : Sample :=
  ⟨d.x,C*d.y,d.g,C*d.k⟩

theorem row_scaled (C : ℤ) (i : Index t) (d : Sample) :
    row t (scaled C d) i=C^(weight t i)*row t d i := by
  cases i <;> simp only [row,term,scaled,weight,mul_pow,pow_succ] <;> ring

theorem unscale {C : ℤ} (h : C≠0) {v : Index t → ℚ} (z : v≠0)
    {α : Type} {f : α → Sample}
    (r : ∀ i, (fun j => (row t (scaled C (f i)) j : ℚ)) ⬝ᵥ v=0) :
    ∃ w : Index t → ℚ, w≠0 ∧ ∀ i, (fun j => (row t (f i) j : ℚ)) ⬝ᵥ w=0 := by
  refine ⟨fun j => (C:ℚ)^(weight t j)*v j,?_,fun i => ?_⟩
  · intro a
    apply z
    funext j
    exact (mul_eq_zero.mp (congrFun a j)).resolve_left (pow_ne_zero _ (by exact_mod_cast h))
  · rw [←r i,dotProduct,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [row_scaled]
    push_cast
    ring

noncomputable def build {n : ℕ} (v : Fin n → ℚ) : ℚ[X] :=
  ∑ i, monomial i.val (v i)

theorem build_coeff {n : ℕ} (v : Fin n → ℚ) (j : Fin n) :
    (build v).coeff j.val = v j := by
  simp [build,coeff_monomial,Fin.val_inj]

theorem build_degree {n : ℕ} (v : Fin n → ℚ) (a : n≤ t+1) :
    (build v).natDegree≤ t := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k b
  unfold build
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial,if_neg (by omega)]

noncomputable def dir (d : Sample) := (d.y:ℚ)/d.x

def Fits (P Q : ℚ[X]) (d : Sample) :=
  (d.g:ℚ)*d.x*P.eval (dir d)+(d.k:ℚ)*Q.eval (dir d)=0

theorem build_term (x y c : ℤ) (nx : x≠0) {n : ℕ}
    (v : Fin n → ℚ) (a : n≤ t+1) :
    ∑ i : Fin n, (term c x y t i:ℚ)*v i =
      (c:ℚ)*x^t*(build v).eval ((y:ℚ)/x) := by
  have nz : (x:ℚ)≠0 := by exact_mod_cast nx
  rw [build,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have l : i.val≤ t := by omega
  rw [eval_monomial,div_pow,term]
  push_cast
  field_simp
  rw [show (x:ℚ)^t=(x:ℚ)^(t-i.val)*(x:ℚ)^i.val by rw [←pow_add,Nat.sub_add_cancel l]]
  ring

#print axioms build_term

end ThreeCubesResearch.Ladder
