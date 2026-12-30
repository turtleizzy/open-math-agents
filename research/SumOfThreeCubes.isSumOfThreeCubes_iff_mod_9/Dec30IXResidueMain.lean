import Dec30IXResidueLocal

/-! A characteristic-zero multiplicity bound for three separated polynomial blocks. -/
namespace ThreeCubesResearch.IX.Residue

open Polynomial IsLocalRing

variable {K : Type*} [Field K]

theorem ring_at_prime (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring K, ¬ IsUnit (p : V) := by
  let A : Subring K := (Int.castRingHom K).range
  have hI : Ideal.span {(p : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨z,hz⟩ := b.property
    have he := congrArg A.subtype hb
    rw [map_mul, map_natCast, map_one] at he
    change (p : K) * (b : K) = 1 at he
    change (z : K) = (b : K) at hz
    have h0 : (p : ℤ) * z = 1 := Int.cast_injective (α:=K) (by
      rw [Int.cast_mul, Int.cast_natCast, hz, he, Int.cast_one])
    have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact hprime.not_isUnit (isUnit_iff_exists_inv.mpr ⟨z,h0⟩)
  obtain ⟨V,_,hin⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hm : (p : V) ∈ maximalIdeal V := by
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact hin ⟨p,Ideal.subset_span rfl,by simp⟩
  exact ⟨V, (mem_maximalIdeal _).mp hm⟩

theorem nonzero_of_coeff {x : K} {a : K[X]} (h : x ∈ a.coeffs) : x ≠ 0 := by
  obtain ⟨n,hn,rfl⟩ := mem_coeffs_iff.mp h
  exact mem_support_iff.mp hn

theorem divide_coeffs (V : ValuationSubring K) {x : K} (hx : x ≠ 0)
    {a : K[X]} (h : ∀ y ∈ a.coeffs, V.valuation y ≤ V.valuation x) :
    ∃ b : V[X], b.map (algebraMap V K) = C x⁻¹ * a ∧ b.natDegree = a.natDegree ∧
      (x ∈ a.coeffs → b.map (residue V) ≠ 0) := by
  have hl : (C x⁻¹ * a) ∈ lifts (algebraMap V K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    by_cases hn : a.coeff n = 0
    · exact ⟨0, by rw [hn, mul_zero, map_zero]⟩
    obtain ⟨r,hr⟩ := (V.valuation_le_iff _ _).mp (h _ (coeff_mem_coeffs hn))
    exact ⟨r,by rw [← hr]; change (r : K) = _; field_simp⟩
  obtain ⟨b,hb : b.map (algebraMap V K) = _⟩ := hl
  refine ⟨b,hb,?_,?_⟩
  · rw [← natDegree_map_eq_of_injective (IsFractionRing.injective V K) b, hb,
      natDegree_C_mul (inv_ne_zero hx)]
  intro hmem hz
  obtain ⟨n,_,hn⟩ := mem_coeffs_iff.mp hmem
  have h1 : b.coeff n = 1 := by
    apply IsFractionRing.injective V K
    rw [← coeff_map, hb, coeff_C_mul, ← hn, inv_mul_cancel₀ hx, map_one]
  have h2 := congrArg (fun u : (ResidueField V)[X] => u.coeff n) hz
  change (b.map (residue V)).coeff n = (0 : (ResidueField V)[X]).coeff n at h2
  rw [coeff_map, h1, map_one, coeff_zero] at h2
  exact one_ne_zero h2

variable [CharZero K]

/-- If the middle block divides the product of the outside blocks up to
powers of X, a zero of multiplicity 2p at X = 1 is impossible. -/
theorem three_block_bound {p d : ℕ} (hp : p.Prime) (ho : 2 < p)
    {a b f : K[X]} (hf : f ≠ 0)
    (da : a.natDegree < p-1) (db : b.natDegree < p-1) (df : f.natDegree < p-1)
    (hdiv : f ∣ X^d * (a*b)) :
    ¬ (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f := by
  classical
  intro hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨V,hp'⟩ := ring_at_prime K hp
  let s := a.coeffs ∪ (b.coeffs ∪ f.coeffs)
  have hs : s.Nonempty := (coeffs_nonempty_iff.mpr hf).mono (by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  obtain ⟨x,hx,h⟩ := s.exists_max_image V.valuation hs
  simp only [s, Finset.mem_union] at hx
  have hx0 : x ≠ 0 := hx.elim nonzero_of_coeff (fun h' => h'.elim nonzero_of_coeff nonzero_of_coeff)
  obtain ⟨a',ha,da',ha'⟩ := divide_coeffs V hx0 (a:=a) (fun y hy =>
    h y (Finset.mem_union_left _ hy))
  obtain ⟨b',hb,db',hb'⟩ := divide_coeffs V hx0 (a:=b) (fun y hy =>
    h y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)))
  obtain ⟨f',hF,df',hF'⟩ := divide_coeffs V hx0 (a:=f) (fun y hy =>
    h y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)))
  refine no_three_blocks_local ho hp' (a:=a') (b:=b') (f:=f') (d:=d)
    (da' ▸ da) (db' ▸ db) (df' ▸ df) (hx.imp ha' (fun h' => h'.imp hb' hF')) ?_ ?_
  · intro hprim
    apply hprim.dvd_of_fraction_map_dvd_fraction_map (K:=K)
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_mul, ha, hb, hF]
    convert mul_dvd_mul (dvd_mul_right (C x⁻¹) (C x⁻¹)) hdiv using 1
    ring
  · have hm : (X - (1 : V[X])).Monic := by simpa using monic_X_sub_C (1 : V)
    apply (map_dvd_map (algebraMap V K) (IsFractionRing.injective V K) (hm.pow _)).mp
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_add, ha, hb, hF]
    convert dvd_mul_of_dvd_right hd (C x⁻¹) using 1
    ring


/-- The bound for any nonzero root in a characteristic-zero field. -/
theorem three_block_bound_at {p d : ℕ} (hp : p.Prime) (ho : 2 < p)
    {a b f : K[X]} (hf : f ≠ 0)
    (da : a.natDegree < p-1) (db : b.natDegree < p-1) (df : f.natDegree < p-1)
    (hdiv : f ∣ X^d * (a*b)) {r : K} (hr : r ≠ 0) :
    ¬ (X - C r)^(2*p) ∣ X^(2*p) * a + b - X^p * f := by
  have unit : IsUnit (C r) := (isUnit_iff_ne_zero.mpr hr).map C
  have dcomp (x : K[X]) : (x.comp (C r * X)).natDegree = x.natDegree := by
    rw [natDegree_comp, natDegree_C_mul hr, natDegree_X, mul_one]
  have mcomp {x y : K[X]} (h : x ∣ y) :
      x.comp (C r * X) ∣ y.comp (C r * X) := by
    obtain ⟨q,rfl⟩ := h
    exact ⟨q.comp (C r * X),mul_comp _ _ _⟩
  intro hd
  apply three_block_bound hp ho
    (a:= C r ^ (2*p) * a.comp (C r * X)) (b:= b.comp (C r * X))
    (f:= C r ^ p * f.comp (C r * X)) (d:=d)
  · exact mul_ne_zero (unit.pow p).ne_zero
      (mt (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hr)).mp hf)
  · rwa [← map_pow, natDegree_C_mul (pow_ne_zero _ hr), dcomp]
  · rwa [dcomp]
  · rwa [← map_pow, natDegree_C_mul (pow_ne_zero _ hr), dcomp]
  · have h' := mcomp hdiv
    rw [mul_comp, mul_comp, pow_comp, X_comp, mul_pow, mul_assoc, (unit.pow d).dvd_mul_left] at h'
    rw [show X^d * (C r ^ (2*p) * a.comp (C r * X) * b.comp (C r * X)) =
      C r ^ (2*p) * (X^d * (a.comp (C r * X) * b.comp (C r * X))) by ring]
    exact mul_dvd_mul (unit.pow p).dvd h'
  · have h' := mcomp hd
    simp only [pow_comp, sub_comp, add_comp, mul_comp, X_comp, C_comp, mul_pow] at h'
    rw [show C r * X - C r = C r * (X-1) by ring, mul_pow] at h'
    convert (dvd_mul_left ((X-1)^(2*p)) (C r ^ (2*p))).trans h' using 1
    ring

#print axioms three_block_bound
#print axioms three_block_bound_at

end ThreeCubesResearch.IX.Residue
