import Dec28SixPlane

/-! The coefficients at primes of the target, and at two, three and seven. -/
namespace ThreeCubesResearch.Sixth

variable {n j r c m : ℤ} {p : ℕ}

theorem axis (h : r∣252*n) :
    A n j ≡ 0 [ZMOD r] ∧ B n j ≡ -1 [ZMOD r] ∧ K n j ≡ -2 [ZMOD r] := by
  have a : A n j ≡ 0 [ZMOD r] := Int.modEq_zero_iff_dvd.mpr (dvd_trans h
    ⟨9*(798*j)^3,by unfold A T;ring⟩)
  have b : B n j ≡ -1 [ZMOD r] := by
    symm
    apply Int.modEq_iff_dvd.mpr
    have e : B n j+1=331955736336*n*j^3*A n j := by unfold A B T;ring
    rw [sub_neg_eq_add,e]
    exact dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp a) _
  refine ⟨a,b,?_⟩
  exact ((a.pow 6).sub (b.pow 6)).mul_left 2

theorem form_axis (h : r∣252*n) :
    form n j c m ≡ m^3-2*c^3 [ZMOD r] := by
  unfold form
  convert (Int.ModEq.refl (m^3)).add (((axis (j:=j) h).2.2).mul_right (c^3)) using 1
  ring

theorem no_B (hp : p.Prime) (h : (p:ℤ)∣252*n) : ¬ (p:ℤ)∣B n j := by
  intro d
  have u := dvd_add d (axis (j:=j) h).2.1.dvd
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one (by simpa using u))

theorem cop_B (hp : p.Prime) (hb : ¬ (p:ℤ)∣B n j) (k : ℕ) :
    IsCoprime ((p:ℤ)^k) (B n j) := (CRSplit.cp_cast hp (CRSplit.cast_ne hb)).pow_left

theorem use_form (hp : p.Prime) (hb : ¬ (p:ℤ)∣B n j) (k : ℕ)
    (he : form n j c m ≡ n [ZMOD (p:ℤ)^k])
    (hu : (p:ℤ)∣n → ¬(p:ℤ)∣c) : At n j p k := by
  obtain ⟨d,e⟩ := back (cop_B hp hb k) he
  exact ⟨c,d,e,hu⟩

#print axioms use_form

end ThreeCubesResearch.Sixth
