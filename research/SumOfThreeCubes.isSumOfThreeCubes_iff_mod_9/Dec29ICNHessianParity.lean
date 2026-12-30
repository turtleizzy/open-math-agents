import Dec29ICNHessianMatrix

/-! Parity makes the normalized Hessian nonsingular as a tensor. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

structure Symmetric (T : I → M ℤ) : Prop where
  swap : ∀ i j k, T i j k = T j i k
  symm : ∀ i j k, T i j k = T i k j

def Normalized (T : I → M ℤ) : Prop :=
  ∀ x y z : ℤ, (x • T 0 + y • T 1 + z • T 2).det = x*y*z

def diagRows (T : I → M ℤ) : M ℤ := Matrix.of fun i j => T i j j

theorem odd_det {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T) :
    ¬ (2:ℤ) ∣ (diagRows T).det := by
  have h : (2:ℤ) ∣ (T 0 + T 1 + T 2).det - (T 0 + T 1).det -
      (T 0 + T 2).det - (T 1 + T 2).det + (T 0).det + (T 1).det + (T 2).det -
      (diagRows T).det := by
    simp only [det_fin_three,Matrix.add_apply,diagRows,Matrix.of_apply,
      ht.symm _ 1 0,ht.symm _ 2 0,ht.symm _ 2 1]
    ring_nf
    omega
  have h₁ : (T 0 + T 1 + T 2).det=1 := by simpa using hn 1 1 1
  have h₂ : (T 0 + T 1).det=0 := by simpa using hn 1 1 0
  have h₃ : (T 0 + T 2).det=0 := by simpa using hn 1 0 1
  have h₄ : (T 1 + T 2).det=0 := by simpa using hn 0 1 1
  have h₅ : (T 0).det=0 := by simpa using hn 1 0 0
  have h₆ : (T 1).det=0 := by simpa using hn 0 1 0
  have h₇ : (T 2).det=0 := by simpa using hn 0 0 1
  omega

def quad (T : I → M ℤ) (v : V ℤ) (i : I) := v ⬝ᵥ (T i *ᵥ v)

private theorem even_quad {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T)
    {v : V ℤ} (hv : ∀ i, quad T v i=0) : ∀ i, (2:ℤ) ∣ v i := by
  let w := fun i => v i ^ 2
  have h : ∀ i, (2:ℤ) ∣ (diagRows T *ᵥ w) i := by
    intro i
    have hi := hv i
    simp only [quad,Matrix.mulVec,vec3_dotProduct,diagRows,Matrix.of_apply,w,
      ht.symm _ 1 0,ht.symm _ 2 0,ht.symm _ 2 1] at hi ⊢
    refine ⟨-(v 0*v 1*T i 0 1 + v 0*v 2*T i 0 2 + v 1*v 2*T i 1 2),?_⟩
    linear_combination hi
  intro i
  have hh : (2:ℤ) ∣ ((diagRows T).adjugate *ᵥ (diagRows T *ᵥ w)) i := by
    rw [Matrix.mulVec,dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _
  have hh' : (2:ℤ) ∣ (diagRows T).det*(v i)^2 := by
    simpa [Matrix.mulVec_mulVec,adjugate_mul,Matrix.smul_mulVec,w] using hh
  exact Int.prime_two.dvd_of_dvd_pow
    ((Int.prime_two.dvd_or_dvd hh').resolve_left (odd_det ht hn))

theorem no_null {T : I → M ℤ} (ht : Symmetric T) (hn : Normalized T)
    {v : V ℤ} (hv : ∀ i, quad T v i=0) : v=0 := by
  have h : ∀ n : ℕ, ∀ (u : V ℤ), (∀ i, quad T u i=0) → ∀ i, (2:ℤ)^n ∣ u i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro u hu i
      choose w hw using even_quad ht hn hu
      have hh : ∀ j, quad T w j = 0 := by
        intro j
        have hj := hu j
        simp only [quad,Matrix.mulVec,vec3_dotProduct,hw] at hj ⊢
        apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
        linear_combination hj
      rw [hw,pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih w hh i)
  ext i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (v i).natAbs v hv i)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

#print axioms odd_det
#print axioms no_null
end ThreeCubesResearch.ICN.Hessian
