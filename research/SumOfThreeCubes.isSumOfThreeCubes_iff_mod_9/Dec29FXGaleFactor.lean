import Mathlib.Algebra.GCDMonoid.Finset
import Dec29FXGaleMap

/-! Removing the common divisor of a column of a primitive symmetric rank-one matrix. -/

namespace ThreeCubesResearch.FX.Gale
open Matrix Finset

variable {n : Type*} [Fintype n]

theorem minors {K : Type*} [Field K] {A : Matrix n n K} (h : A.rank ≤ 1)
    (i j k l : n) : A i k * A j l = A i l * A j k := by
  have low := (A.rank_submatrix_le ![i,j] ![k,l]).trans h
  have det : (A.submatrix ![i,j] ![k,l]).det = 0 := by
    by_contra e
    rw [rank_of_det_ne_zero e] at low
    simp at low
  rw [det_fin_two,sub_eq_zero] at det
  exact det

section
variable {A : Type*} [CommRing A] [IsDomain A] [NormalizedGCDMonoid A]

theorem primitive_multiple {u w : n → A} (hu : univ.gcd u = 1)
    (i : n) (hi : u i ≠ 0) (h : ∀ j, w i * u j = u i * w j) :
    ∃ c, ∀ j, w j = u j * c := by
  have d : u i ∣ w i := by
    have e := univ.gcd_mul_left' u (w i)
    rw [hu, mul_one] at e
    exact e.dvd_iff_dvd_right.mp (Finset.dvd_gcd (fun j _ => ⟨w j,h j⟩))
  obtain ⟨c,hc⟩ := d
  refine ⟨c,fun j => mul_left_cancel₀ hi ?_⟩
  rw [← h j,hc]
  ring

theorem primitive_symmetric (M : Matrix n n A)
    (hp : ∀ a, (∀ i j, a ∣ M i j) → IsUnit a)
    (hs : ∀ i j, M i j = M j i)
    (hm : ∀ i j k l, M i k * M j l = M i l * M j k) :
    ∃ (c : A) (u : n → A), IsUnit c ∧ univ.gcd u = 1 ∧
                       ∀ i j, M i j = c * (u i * u j) := by
  have nz : ∃ i k, M i k ≠ 0 := by
    by_contra! z
    exact (hp 0 (fun i j => by simp [z])).ne_zero rfl
  obtain ⟨i,k,ne⟩ := nz
  let d := univ.gcd (M.col k)
  obtain ⟨u,eq,gu⟩ := Finset.extract_gcd (M.col k) ⟨i,mem_univ _⟩
  have H (j : n) : M j k = d * u j := eq j (mem_univ _)
  rw [H] at ne
  have dn := left_ne_zero_of_mul ne
  have ui := right_ne_zero_of_mul ne
  have col (l : n) : ∃ c, ∀ j, M j l = u j * c := by
    apply primitive_multiple (w:=M.col l) gu i ui
    intro j
    change M i l * u j = u i * M j l
    apply mul_left_cancel₀ dn
    rw [mul_left_comm, ← H, ← hm i j k l, H i, mul_assoc]
  choose w hw using col
  obtain ⟨c,hc⟩ := primitive_multiple (w:=w) gu i ui (fun j => by
    rw [mul_comm, ← hw i j, hs, hw])
  have ans (j l : n) : M j l = c * (u j * u l) := by rw [hw,hc]; ring
  exact ⟨c,u,hp c (fun j l => ⟨_,ans j l⟩),gu,ans⟩

theorem gale_factor {K : Type*} [Field K] (f : A →+* K) (fi : Function.Injective f)
    {P R : Columns K} {d : Six K} {x : Three K}
    (hp : P.rank = 3) (hr : R.rank = 3) (hpr : P * Rᵀ = 0)
    (h : ∀ i, d i ≠ 0) (hx : P * diagonal d * Pᵀ = vecMulVec x x)
    (M : Matrix (Fin 3) (Fin 3) A) (he : ∀ i j, f (M i j) = (R * diagonal (five d) * Rᵀ) i j)
    (hg : ∀ a, (∀ i j, a ∣ M i j) → IsUnit a) :
    ∃ (c : A) (u : Three A), IsUnit c ∧ univ.gcd u = 1 ∧
                       ∀ i j, M i j = c * (u i * u j) := by
  have low : (R * diagonal (five d) * Rᵀ).rank ≤ 1 := by
    rw [← five_rank hp hr hpr h, hx]
    exact rank_vecMulVec_le _ _
  apply primitive_symmetric M hg
  · intro i j
    apply fi
    rw [he,he,mul_apply,mul_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_diagonal, mul_diagonal,transpose_apply,transpose_apply]
    ring
  · intro i j k l
    apply fi
    simp only [map_mul,he]
    exact minors low i j k l

end

#print axioms minors
#print axioms primitive_multiple
#print axioms primitive_symmetric
#print axioms gale_factor
end ThreeCubesResearch.FX.Gale
