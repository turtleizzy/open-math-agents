import Dec29FXMeshLineHeight

/-! From a simplex of weights to nearby moduli with a large common divisor. -/
namespace ThreeCubesResearch.MeshSharp
open MeshIncidence Finset

variable {S : Finset ℕ} {n : ℤ} {M Q r : ℕ} {A : Finset ↥S}
  {x y : Coord ↥S}

noncomputable def resolution (Q : ℕ) : ℝ := Real.log 2 / Real.log Q

noncomputable def exponent (Q : ℕ) (x : Coord ↥S) (i : ↥S) : ℕ :=
  ⌊x i * Real.log Q / Real.log (i.val : ℝ)⌋₊

noncomputable def weight (Q r : ℕ) (x : Coord ↥S) : ℕ :=
  ∏ i : ↥S, i.val^(exponent Q x i - r)

def primesOf (A : Finset ↥S) := A.image Subtype.val

theorem primesOf.subset (A : Finset ↥S) : primesOf A ⊆ S := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact i.property

theorem resolution_pos (h : 2 ≤ Q) : 0 < resolution Q :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by exact_mod_cast (show 1 < Q by omega)))

theorem weight_pos (ps : PrimeSet S n M) (Q r : ℕ) (x : Coord ↥S) :
    0 < weight Q r x :=
  prod_pos fun i _ => pow_pos (ps i i.property).1.pos _

theorem weight_frame (h : Weights A x) (Q r : ℕ) :
    weight Q r x = ∏ i ∈ A, i.val^(exponent Q x i - r) := by
  unfold weight
  exact (prod_subset (subset_univ _) fun i _ hi => by
    simp [exponent,h.support i hi]).symm

theorem exponent_bounds (ps : PrimeSet S n M) (big : 2 ≤ Q)
    (h : Weights A x) (i : ↥S) (r : ℕ) :
    let d := ((exponent Q x i - r : ℕ) : ℝ) * Real.log (i.val : ℝ)
    d ≤ x i * Real.log Q ∧ x i * Real.log Q ≤ d + (r+1)*Real.log (M : ℝ) := by
  obtain ⟨pr,mp,_⟩ := ps i i.property
  have lp := Real.log_pos (show (1:ℝ) < i.val by exact_mod_cast pr.one_lt)
  have lq := Real.log_pos (show (1:ℝ) < Q by exact_mod_cast (show 1 < Q by omega))
  have p := Nat.floor_le (div_nonneg (mul_nonneg (h.pos i) lq.le) lp.le)
  have q := Nat.lt_floor_add_one (x i * Real.log Q / Real.log (i.val : ℝ))
  change (exponent Q x i : ℝ) ≤ _ at p
  change _ < (exponent Q x i : ℝ) + 1 at q
  have a : ((exponent Q x i - r : ℕ) : ℝ) ≤ (exponent Q x i : ℝ) := by
    exact_mod_cast Nat.sub_le (exponent Q x i) r
  have b : (exponent Q x i : ℝ) ≤ ((exponent Q x i - r : ℕ) : ℝ) + (r:ℝ) := by
    exact_mod_cast (show exponent Q x i ≤ exponent Q x i-r+r by omega)
  have logm := Real.log_le_log (show (0:ℝ) < i.val by exact_mod_cast pr.pos)
    (show (i.val:ℝ) ≤ M by exact_mod_cast mp)
  refine ⟨(mul_le_mul_of_nonneg_right a lp.le).trans ((le_div_iff₀ lp).mp p),?_⟩
  have t := (div_lt_iff₀ lp).mp q
  linarith [mul_le_mul_of_nonneg_right b lp.le,
    mul_le_mul_of_nonneg_left logm (by positivity : (0:ℝ) ≤ (r:ℝ)+1)]

theorem weight_bounds (ps : PrimeSet S n M) (big : 2 ≤ Q)
    (h : Weights A x) (ha : A.card ≤ 4) (r : ℕ) :
    weight Q r x ≤ Q ∧ Q ≤ weight Q r x * M^(4*(r+1)) := by
  have an : A.Nonempty := card_pos.mp ((Patch.one h (le_refl (0:ℝ))).nonempty_face
    (singleton_nonempty _))
  obtain ⟨i0,_⟩ := an
  have hm := (ps i0 i0.property).1.one_lt.trans_le (ps i0 i0.property).2.1
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have qp : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have pos : 0 < (weight Q r x : ℝ) := by exact_mod_cast weight_pos ps Q r x
  have mass : ∑ i ∈ A, x i * Real.log Q = Real.log Q := by
    rw [← Finset.sum_mul, sum_subset (subset_univ A)
      (fun i _ hi => h.support i hi),h.mass,one_mul]
  let d := fun i : ↥S => ((exponent Q x i-r : ℕ):ℝ) * Real.log (i.val:ℝ)
  have lg : Real.log (weight Q r x : ℝ) = ∑ i ∈ A, d i := by
    rw [weight_frame h, Nat.cast_prod,Real.log_prod]
    · simp [d,Real.log_pow]
    · intro i _
      exact_mod_cast (pow_pos (ps i i.property).1.pos (exponent Q x i-r)).ne'
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    apply (Real.log_le_log_iff pos qp).mp
    rw [lg,← mass]
    exact sum_le_sum fun i _ => (exponent_bounds ps big h i r).1
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow]
    apply (Real.log_le_log_iff qp (mul_pos pos (pow_pos mp _))).mp
    rw [Real.log_mul pos.ne' (pow_pos mp _).ne',lg,Real.log_pow]
    calc
      _ = ∑ i ∈ A, x i*Real.log Q := mass.symm
      _ ≤ ∑ i ∈ A, (d i + (r+1)*Real.log (M:ℝ)) :=
        sum_le_sum fun i _ => (exponent_bounds ps big h i r).2
      _ = (∑ i ∈ A, d i) + (A.card:ℝ)*((r+1)*Real.log (M:ℝ)) := by
        simp [sum_add_distrib]
      _ ≤ (∑ i ∈ A, d i) + 4*((r+1)*Real.log (M:ℝ)) := by
        have := Real.log_pos (show (1:ℝ)<M by exact_mod_cast hm)
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ha)
          (by positivity)) _
      _ = _ := by push_cast; ring

theorem weight_close (ps : PrimeSet S n M) (big : 2 ≤ Q)
    (hx : Weights A x) (_hy : Weights A y) (h : near (resolution Q) x y) :
    weight Q 1 x ∣ weight Q 0 y := by
  apply prod_dvd_prod_of_dvd
  intro i _
  apply pow_dvd_pow
  have pr := (ps i i.property).1
  have lq := Real.log_pos (show (1:ℝ)<Q by exact_mod_cast (show 1 < Q by omega))
  have lp := Real.log_pos (show (1:ℝ) < i.val by exact_mod_cast pr.one_lt)
  have tiny := (le_div_iff₀ lq).mp ((abs_le.mp (h i)).2)
  have logp := Real.log_le_log (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ) ≤ i.val by exact_mod_cast pr.two_le)
  have a := (exponent_bounds ps big hx i 0).1
  simp only [Nat.sub_zero] at a
  have b := (div_lt_iff₀ lp).mp (Nat.lt_floor_add_one (y i * Real.log Q / Real.log (i.val:ℝ)))
  change _ < ((exponent Q y i:ℝ)+1)*_ at b
  have z : (exponent Q x i:ℝ) < (exponent Q y i:ℝ)+2 := by
    apply lt_of_mul_lt_mul_right _ lp.le
    linarith
  have : exponent Q x i < exponent Q y i+2 := by exact_mod_cast z
  omega

theorem weight_support (ps : PrimeSet S n M) (h : Weights A x)
    (p : ℕ) (pr : p.Prime) (d : p ∣ weight Q r x) : p ∈ primesOf A := by
  rw [weight_frame h] at d
  obtain ⟨i,hi,div⟩ := (pr.prime.dvd_finsetProd_iff _).mp d
  have e := (Nat.prime_dvd_prime_iff_eq pr (ps i i.property).1).mp (pr.dvd_of_dvd_pow div)
  exact mem_image.mpr ⟨i,hi,e.symm⟩

theorem weight_coprime (ps : PrimeSet S n M) (Q r : ℕ) (x : Coord ↥S) :
    IsCoprime ((weight Q r x:ℕ):ℤ) (3*n) := by
  rw [weight,Nat.cast_prod]
  apply IsCoprime.prod_left
  intro i _
  rw [Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp (ps i i.property).1).coprime_iff_not_dvd.mpr
    (ps i i.property).2.2).pow_left

#print axioms weight_bounds
#print axioms weight_close
#print axioms weight_support
#print axioms weight_coprime

end ThreeCubesResearch.MeshSharp
