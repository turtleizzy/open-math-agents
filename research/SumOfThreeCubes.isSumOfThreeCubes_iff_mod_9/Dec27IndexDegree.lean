import Dec27IndexLinear

/-! The degree of a sum of cubes of ternary linear forms when it has no zero
at a nontrivial point over the coefficient field. -/
namespace ThreeCubesResearch.CubicIndex
open Polynomial

noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

def EmptyForm (w : ι → K) (l : ι → Fin 3 → K) : Prop :=
  ∀ a : Fin 3 → K, (∑ i, w i*(∑ j, l i j*a j)^3)=0 → ∀ j, a j=0

def lin (l : Fin 3 → K) (b : Fin 3 → K[X]) :=
  ∑ j, C (l j)*b j

def form (w : ι → K) (l : ι → Fin 3 → K) (b : Fin 3 → K[X]) :=
  ∑ i, C (w i)*lin (l i) b^3

variable {w : ι → K} {l : ι → Fin 3 → K} {b : Fin 3 → K[X]} {m : ℕ}

theorem lin_degree (h : ∀ j, (b j).natDegree ≤ m) (r : Fin 3 → K) :
    (lin r b).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  exact fun i _ => (natDegree_C_mul_le _ _).trans (h i)

theorem total_degree (h : ∀ j, (b j).natDegree ≤ m) (w : ι → K)
    (l : ι → Fin 3 → K) : (form w l b).natDegree ≤ 3*m := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left _ (lin_degree h (l i))

theorem top_coeff (he : EmptyForm w l) (h : ∀ j, (b j).natDegree ≤ m)
    (hb : ∃ i, (b i).coeff m ≠ 0) : (form w l b).coeff (3*m) ≠ 0 := by
  intro hz
  apply (not_forall.mpr hb)
  apply he
  rw [form,finsetSum_coeff] at hz
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul,coeff_pow_of_natDegree_le (lin_degree h (l i)),lin,finsetSum_coeff]
  simp only [coeff_C_mul]

theorem exact_degree (he : EmptyForm w l) (hb : ∃ i, b i≠0) :
    form w l b≠0 ∧ 3 ∣ (form w l b).natDegree := by
  classical
  let S := Finset.univ.filter fun i => b i≠0
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hb
    exact ⟨i,by simp [S,hi]⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image S (fun i => (b i).natDegree) hs
  have h : ∀ i, (b i).natDegree ≤ (b j).natDegree := by
    intro i
    by_cases hi : b i=0
    · simp [hi]
    · exact hm i (by simp [S,hi])
  have ht := top_coeff he h ⟨j,by
    rw [coeff_natDegree,leadingCoeff_ne_zero]
    exact (Finset.mem_filter.mp hj).2⟩
  exact ⟨fun e => ht (by rw [e,coeff_zero]),
    ⟨(b j).natDegree,natDegree_eq_of_le_of_coeff_ne_zero (total_degree h w l) ht⟩⟩

theorem scale (w : ι → K) (l : ι → Fin 3 → K) (b : Fin 3 → K[X]) (r : K[X]) :
    form w l (fun i => r*b i)=r^3*form w l b := by
  unfold form lin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∑ j, C (l i j)*(r*b j)) = r*∑ j, C (l i j)*b j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  ring

#print axioms exact_degree

end
end ThreeCubesResearch.CubicIndex
