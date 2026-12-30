import Dec29FXGaleRank

/-! The two commutation arguments and exclusion of singular approximate eigenmaps. -/
namespace ThreeCubesResearch.FX.Rigid
open Matrix

variable {ι : Type*} [Fintype ι]

section
variable {K : Type*} [CommRing K] {j : ι} {M N : Matrix ι ι K}

theorem corner_commutator (m : ∀ i, i ≠ j → M i j = 0)
    (n : ∀ i, i ≠ j → N i j = 0) :
    ∀ i, (M*N-N*M) i j = 0 := by
  classical
  intro i
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun k _ hk => by rw [n k hk,mul_zero]),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun k _ hk => by rw [m k hk,mul_zero])]
  by_cases e : i=j
  · rw [e,mul_comm,sub_self]
  rw [m i e,n i e,zero_mul,zero_mul,sub_self]
end

def noSmall (P : ι → ℤ) (q H : ℤ) : Prop :=
  ∀ v : ι → ℤ, (∀ i, |v i| ≤ H) → q ∣ P ⬝ᵥ v → v = 0

def approx (P : ι → ℤ) (M : Matrix ι ι ℤ) (a q : ℤ) : Prop :=
  ∃ w : ι → ℤ, P ᵥ* M = a • P + q • w

variable {M N : Matrix ι ι ℤ} {P v : ι → ℤ} {a b q H p : ℤ} {h : ℕ}

theorem commute (hs : noSmall P q H)
    (hm : approx P M a q) (hn : approx P N b q)
    (bd : ∀ i j, |(M*N-N*M) i j| ≤ H) :
    M*N = N*M := by
  obtain ⟨u,hu⟩ := hm
  obtain ⟨w,hw⟩ := hn
  have e : P ᵥ* (M*N-N*M) = q • (a • w + u ᵥ* N - b • u - w ᵥ* M) := by
    rw [vecMul_sub,←vecMul_vecMul,←vecMul_vecMul,hu,hw,add_vecMul,add_vecMul,
      smul_vecMul,smul_vecMul,smul_vecMul,smul_vecMul,hu,hw]
    ext j
    simp
    ring
  apply sub_eq_zero.mp
  ext i j
  have z := hs ((M*N-N*M).col j) (fun k => bd k j)
    ⟨_,congrFun e j⟩
  exact congrFun z i

theorem half_precision (hp : Prime p) (m : p^(2*h) ∣ a*b) :
    p^h ∣ a ∨ p^h ∣ b := by
  induction h generalizing a b with
  | zero => simp
  | succ h ih =>
    by_cases ha : p ∣ a
    · obtain ⟨a,rfl⟩ := ha
      by_cases hb : p ∣ b
      · obtain ⟨b,rfl⟩ := hb
        rw [mul_mul_mul_comm,←sq,show 2*(h+1)=2+2*h by omega,
          pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at m
        rw [pow_succ',mul_dvd_mul_iff_left hp.ne_zero,mul_dvd_mul_iff_left hp.ne_zero]
        exact ih m
      left
      exact (pow_dvd_pow p (by omega : h+1 ≤ 2*(h+1))).trans
        (hp.pow_dvd_of_dvd_mul_right _ hb m)
    right
    exact (pow_dvd_pow p (by omega : h+1 ≤ 2*(h+1))).trans
      (hp.pow_dvd_of_dvd_mul_left _ ha m)

theorem singular_zero (hp : Prime p) (hs : noSmall P (p^h) H)
    (hm : approx P M a (p^(2*h))) (bd : ∀ i j, |M i j| ≤ H)
    (nv : v ≠ 0) (bv : ∀ i, |v i| ≤ H) (ker : M *ᵥ v = 0) :
    M = 0 := by
  obtain ⟨w,hw⟩ := hm
  have e : p^(2*h) ∣ a * (P ⬝ᵥ v) := by
    have t := dotProduct_mulVec P M v
    rw [ker,hw,dotProduct_zero,add_dotProduct,smul_dotProduct,smul_dotProduct] at t
    refine ⟨-(w ⬝ᵥ v),?_⟩
    simp only [smul_eq_mul] at t
    linarith
  rcases half_precision hp e with ha|hb
  · ext i j
    have d : p^h ∣ P ⬝ᵥ M.col j := by
      rw [←vecMul_apply,hw,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      exact dvd_add (dvd_mul_of_dvd_left ha _)
        (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : h ≤ 2*h)) _)
    exact congrFun (hs (M.col j) (fun k => bd k j) d) i
  · exact (nv (hs v bv hb)).elim

#print axioms corner_commutator
#print axioms commute
#print axioms half_precision
#print axioms singular_zero
end ThreeCubesResearch.FX.Rigid
