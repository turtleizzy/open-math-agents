import RamifiedTotalSum

/-! Recovering integral points on a fixed sum plane from signed divisor
residues. A single prime excludes the total of the marked 114 half. -/
namespace ThreeCubesResearch.TotalSumDivisorCharacters

theorem recover_sum {a b c K S M : ℤ} (prod : a*b*c=K) (nz : K≠0)
    (large : 3*K.natAbs+(2*S).natAbs<M.natAbs)
    (modulus : M ∣ a+b+c-2*S) : a+b+c=2*S := by
  have ha := Int.natAbs_le_of_dvd_ne_zero
    (show a∣K from ⟨b*c,by rw [← prod]; ring⟩) nz
  have hb := Int.natAbs_le_of_dvd_ne_zero
    (show b∣K from ⟨a*c,by rw [← prod]; ring⟩) nz
  have hc := Int.natAbs_le_of_dvd_ne_zero
    (show c∣K from ⟨a*b,by rw [← prod]; ring⟩) nz
  have h₁ := Int.natAbs_add_le a b
  have h₂ := Int.natAbs_add_le (a+b) c
  have h₃ := Int.natAbs_sub_le (a+b+c) (2*S)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs modulus (by omega))

abbrev Triple := ℤ × ℤ × ℤ

/-- Place each prime factor in one of three signed integer factors. -/
def negativeProducts : List ℤ → List Triple
  | [] => [(-1,1,1),(1,-1,1),(1,1,-1),(-1,-1,-1)]
  | p::ps => (negativeProducts ps).flatMap fun (a,b,c) =>
      [(p*a,b,c),(a,p*b,c),(a,b,p*c)]

theorem negativeProducts_complete (ps : List ℤ) (primes : ∀ p∈ps, Prime p)
    (a b c : ℤ) (prod : a*b*c= -ps.prod) : (a,b,c) ∈ negativeProducts ps := by
  induction ps generalizing a b c with
  | nil =>
    simp only [List.prod_nil] at prod
    have unit_of {d e : ℤ} (h : d*e=(-1:ℤ)) : d=1 ∨ d= -1 := by
      exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left
        (show IsUnit (d*e) by rw [h]; exact isUnit_neg_one))
    have ha := unit_of (d:=a) (e:=b*c) (by linear_combination prod)
    have hb := unit_of (d:=b) (e:=a*c) (by linear_combination prod)
    have hc := unit_of (d:=c) (e:=a*b) (by linear_combination prod)
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      norm_num [negativeProducts] at *
  | cons p ps ih =>
    have hp := primes p (by simp)
    have tail : ∀ q∈ps, Prime q := fun q h => primes q (by simp [h])
    simp only [List.prod_cons,neg_mul_eq_mul_neg] at prod
    have dv : p∣a*b*c := ⟨-ps.prod,prod⟩
    simp only [negativeProducts,List.mem_flatMap]
    rcases hp.dvd_mul.mp dv with hab|hc
    · rcases hp.dvd_mul.mp hab with ha|hb
      · obtain ⟨a',rfl⟩ := ha
        have h : p*(a'*b*c)=p*(-ps.prod) := by linear_combination prod
        refine ⟨(a',b,c),ih tail a' b c (mul_left_cancel₀ hp.ne_zero h),?_⟩
        simp
      · obtain ⟨b',rfl⟩ := hb
        have h : p*(a*b'*c)=p*(-ps.prod) := by linear_combination prod
        refine ⟨(a,b',c),ih tail a b' c (mul_left_cancel₀ hp.ne_zero h),?_⟩
        simp
    · obtain ⟨c',rfl⟩ := hc
      have h : p*(a*b*c')=p*(-ps.prod) := by linear_combination prod
      refine ⟨(a,b,c'),ih tail a b c' (mul_left_cancel₀ hp.ne_zero h),?_⟩
      simp

private def factors : List ℤ := [2,308597,69880621,2607791]

set_option maxRecDepth 8192 in
theorem no_residue_at_53 (a b c : ℤ) (prod : a*b*c= -112473765044312719934) :
    ¬ 53 ∣ a+b+c-2*(-6961842) := by
  have prime : ∀ p∈factors, Prime p := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl|rfl|rfl) <;> norm_num [Int.prime_iff_natAbs_prime]
  have h := negativeProducts_complete factors prime a b c (by simpa [factors] using prod)
  have table : (negativeProducts factors).all (fun (u,v,w) =>
      decide (¬ (53:ℤ)∣u+v+w-2*(-6961842)))=true := by decide
  simpa using (List.all_eq_true.mp table (a,b,c) h)

theorem no_mark_at_half_total :
    ¬ ∃ x y z : ℤ, x+y+z= -6961842 ∧ x^3+y^3+z^3=114 := by
  intro p
  obtain ⟨a,b,c,h,prod⟩ :=
    (RamifiedTotalSum.factor_iff 114 (-6961842) (-112473765044312719934) (by norm_num)).mp p
  exact no_residue_at_53 a b c prod (by rw [h,sub_self]; exact dvd_zero _)

#print axioms recover_sum
#print axioms negativeProducts_complete
#print axioms no_mark_at_half_total
end ThreeCubesResearch.TotalSumDivisorCharacters
