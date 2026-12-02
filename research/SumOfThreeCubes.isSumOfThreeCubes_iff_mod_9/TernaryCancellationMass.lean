import PrimitiveCubeCounts

/-! Every primitive mod-3 triple contributing to an admissible level has
exactly the same number of lifts at each deeper power of three. -/
namespace ThreeCubesResearch.TernaryCancellationMass
open CancellationCounts PrimitiveCubeCounts

private theorem cube_period (q : ℕ) (x y : Fin 3 → ℤ)
    (h : ∀ i,x i ≡ y i [ZMOD (q:ℤ)]) :
    sumCubes x ≡ sumCubes y [ZMOD (q:ℤ)] := by
  simpa only [sumCubes,Fin.sum_univ_three] using (((h 0).pow 3).add ((h 1).pow 3)).add ((h 2).pow 3)

private theorem row_period (q : ℕ) (d : V 3) (x y : Fin 3 → ℤ)
    (h : ∀ i,x i ≡ y i [ZMOD (q:ℤ)]) :
    level d x ≡ level d y [ZMOD (q:ℤ)] := by
  have single (i : Fin 3) : shift ((d i).val:ℤ) (x i) ≡ shift ((d i).val:ℤ) (y i) [ZMOD (q:ℤ)] :=
    ((((h i).mul_left _).add (((h i).pow 2).mul_left _)).add (((h i).pow 3).mul_left _))
  simpa only [level,Fin.sum_univ_three] using ((single 0).add (single 1)).add (single 2)

private theorem expand (d : V 3) (x : Fin 3 → ℤ) :
    sumCubes (fun i => (d i).val+3*x i) =
      sumCubes (fun i => (d i).val)+9*level d x := by
  simp only [sumCubes,level,shift,Fin.sum_univ_three]
  ring

private theorem cancel_mod {a q u v s : ℤ} (ha : a≠0) :
    s+a*u ≡ s+a*v [ZMOD a*q] ↔ u ≡ v [ZMOD q] := by
  simp only [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨z,eq⟩
    refine ⟨z,?_⟩
    apply mul_left_cancel₀ ha
    linear_combination eq
  · rintro ⟨z,eq⟩
    exact ⟨z,by linear_combination a*eq⟩

def rowCount (d : V 3) (m : ℕ) (n : ℤ) : ℕ :=
  ∑ t : V m, if sumCubes (fun i => (d i).val+3*((t i).val:ℤ)) ≡ n [ZMOD (3*(m:ℤ))]
    then 1 else 0

theorem count_parts (m : ℕ) (n : ℤ) :
    count (m*3) n=∑ d : V 3,rowCount d m n := by
  unfold count rowCount
  rw [digit_sum m 3 (fun x => if sumCubes (fun i => (x i:ℤ)) ≡ n [ZMOD (↑(m*3):ℤ)] then 1 else 0)]
  simp [Nat.cast_mul,mul_comm (m:ℤ) 3]

theorem primitive_row (k : ℕ) (n : ℤ) (d : V 3) (good : goodDigit d) :
    rowCount d (3*3^k) n = if sumCubes (fun i => (d i).val) ≡ n [ZMOD 9]
      then 27*(3^k)^2 else 0 := by
  let s := sumCubes (fun i => (d i).val)
  let q := 3^k
  have mod' : 3*((3*q:ℕ):ℤ)=9*(q:ℤ) := by push_cast; ring
  by_cases low : s ≡ n [ZMOD 9]
  · rw [if_pos low]
    obtain ⟨c,ec⟩ := Int.modEq_iff_dvd.mp low
    have val : n=s+9*c := by linarith
    have iff' (x : Fin 3 → ℤ) : sumCubes (fun i => (d i).val+3*x i) ≡ n [ZMOD 3*((3*q:ℕ):ℤ)] ↔
        level d x ≡ c [ZMOD (q:ℤ)] := by
      rw [expand,mod',val]; exact cancel_mod (by decide)
    unfold rowCount
    change (∑ t : V (3*q), if sumCubes (fun i => (d i).val+3*((t i).val:ℤ)) ≡ n [ZMOD 3*((3*q:ℕ):ℤ)] then 1 else 0 : ℕ)=_
    simp_rw [iff']
    rw [repeat_sum 3 q (fun x => if level d x ≡ c [ZMOD (q:ℤ)] then 1 else 0)]
    · rw [primitive k d good c]
      rfl
    · intro x y hxy
      have ok := row_period q d x y hxy
      by_cases h : level d x ≡ c [ZMOD (q:ℤ)]
      · simp [h,ok.symm.trans h]
      · have hy : ¬level d y ≡ c [ZMOD (q:ℤ)] := fun hh => h (ok.trans hh)
        simp [h,hy]
  · rw [if_neg low]
    apply Finset.sum_eq_zero
    intro t _
    apply if_neg
    intro hh
    rw [mod'] at hh
    have smaller := hh.of_mul_right (q:ℤ)
    apply low
    apply Int.ModEq.trans _ smaller
    rw [expand]
    exact Int.modEq_iff_dvd.mpr ⟨level d (fun i => (t i).val),by dsimp [s]; ring⟩

/-- Every primitive contribution counted separately from the single zero
row. This identity is valid even if the target is zero. -/
theorem count_primitive (k : ℕ) (n : ℤ) :
    count ((3*3^k)*3) n = rowCount 0 (3*3^k) n + 27*(3^k)^2*rows n := by
  rw [count_parts]
  have each (d : V 3) :
      rowCount d (3*3^k) n = (if d=0 then rowCount 0 (3*3^k) n else 0) +
        (27*(3^k)^2)*(if goodDigit d ∧ sumCubes (fun i => (d i).val) ≡ n [ZMOD 9] then 1 else 0) := by
    by_cases z : d=0
    · subst d; simp [goodDigit]
    · have g : goodDigit d := by simpa [goodDigit,funext_iff] using z
      by_cases low : sumCubes (fun i => (d i).val) ≡ n [ZMOD 9] <;> simp [primitive_row k n d g,z,g,low]
  rw [Finset.sum_congr rfl (fun d _ => each d)]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp [rows]

/-- The row cleared by 3 for the target 27*n has exactly 3^6 times
the unrestricted count for n, with three powers removed from the modulus. -/
theorem divisible_row (q : ℕ) (n : ℤ) :
    rowCount 0 (9*q) (27*n)=729*count q n := by
  have zero_case (x : Fin 3 → ℤ) :
      sumCubes (fun i => ((0 : V 3) i).val+3*x i) ≡ 27*n [ZMOD 3*((9*q:ℕ):ℤ)] ↔
      sumCubes x ≡ n [ZMOD (q:ℤ)] := by
    have eq : sumCubes (fun i => ((0 : V 3) i).val+3*x i)=27*sumCubes x := by
      simp [sumCubes,Fin.sum_univ_three]; ring
    rw [eq,show 3*((9*q:ℕ):ℤ)=27*(q:ℤ) by push_cast; ring]
    simpa only [zero_add] using (cancel_mod (s:=0) (a:=27) (q:=(q:ℤ)) (u:=sumCubes x) (v:=n) (by decide))
  unfold rowCount count
  simp_rw [zero_case]
  apply repeat_sum 9 q (fun x => if sumCubes x ≡ n [ZMOD (q:ℤ)] then 1 else 0)
  intro x y hxy
  have ok := cube_period q x y hxy
  by_cases h : sumCubes x ≡ n [ZMOD (q:ℤ)]
  · simp [h,ok.symm.trans h]
  · have hy : ¬sumCubes y ≡ n [ZMOD (q:ℤ)] := fun hh => h (ok.trans hh)
    simp [h,hy]

#print axioms count_parts
#print axioms primitive_row
#print axioms count_primitive
#print axioms divisible_row
end ThreeCubesResearch.TernaryCancellationMass
