import Dec30IXResidueBlocks

/-! Extracting the first correction modulo a rational prime, including ramified valuation rings. -/
namespace ThreeCubesResearch.IX.Residue

open Polynomial

variable {R : Type*} [CommRing R]

theorem remove_content [IsDomain R] [IsGCDMonoid R] {c : R} (hc : c ≠ 0)
    {f y : R[X]} (hf : f.IsPrimitive) (hd : f ∣ C c * y) : f ∣ y := by
  let g := algebraMap R (FractionRing R)
  apply hf.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing R)
  have h : g c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hc
  have hu := (isUnit_iff_ne_zero.mpr h).map (C : FractionRing R →+* (FractionRing R)[X])
  have h' := Polynomial.map_dvd g hd
  rw [Polynomial.map_mul, map_C, hu.dvd_mul_left] at h'
  exact h'

theorem content_of_map_zero {q : R} {a : R[X]}
    (hz : a.map (Ideal.Quotient.mk (Ideal.span {q})) = 0) : C q ∣ a := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    ← coeff_map, hz, coeff_zero]

variable {p : ℕ} [Fact p.Prime]

theorem lift_blocks (hp : ¬IsUnit (p : R)) {a b f : R[X]} (da : a.natDegree < p)
    (db : b.natDegree < p) (df : f.natDegree < p)
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f) :
    ∃ u v l : R[X], 2 * a - f = C (p : R) * u ∧ 2 * b - f = C (p : R) * v ∧
        X ^ p - 1 - (X - 1) ^ p = C (p : R) * l := by
  let I : Ideal R := Ideal.span {(p : R)}
  let g := Ideal.Quotient.mk I
  have hne : I ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hp
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  let : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast g, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl)
  have h' := Polynomial.map_dvd g hd
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_one] at h'
  obtain ⟨hu,hv⟩ := first_blocks
    (lt_of_le_of_lt natDegree_map_le da) (lt_of_le_of_lt natDegree_map_le db)
    (lt_of_le_of_lt natDegree_map_le df) h'
  have ha : C (p : R) ∣ 2 * a - f := content_of_map_zero (by
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat] using hu)
  have hb : C (p : R) ∣ 2 * b - f := content_of_map_zero (by
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat] using hv)
  have hl : C (p : R) ∣ X ^ p - 1 - (X - 1) ^ p := content_of_map_zero (by
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, map_X]
    rw [x_pow_frob (p:=p)]
    ring)
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨l,hl⟩ := hl
  exact ⟨u,v,l,hu,hv,hl⟩

variable [IsDomain R] [CharZero R]

theorem cost_correction {a f u : R[X]} (da : a.natDegree < p-1) (df : f.natDegree < p-1)
    (hu : 2 * a - f = C (p : R) * u) : u.natDegree < p-1 := by
  have h0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← natDegree_C_mul (p:=u) h0, ← hu, two_mul]
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
    (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt da da)) df)

theorem derive_log {l : R[X]} (hl : X ^ p - 1 - (X - 1) ^ p = C (p : R) * l) :
    derivative l = X^(p-1) - (X - 1)^(p-1) := by
  have h0 : C (p : R) ≠ 0 :=
    C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hd := congrArg derivative hl
  simp only [derivative_sub, derivative_pow, derivative_one, derivative_X, sub_zero,
    mul_one, derivative_C_mul] at hd
  exact mul_left_cancel₀ h0 (by rw [← hd, mul_sub])

variable [IsGCDMonoid R]

theorem extract_correction {a b f u v l : R[X]}
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f)
    (hu : 2 * a - f = C (p : R) * u) (hv : 2 * b - f = C (p : R) * v)
    (hl : X ^ p - 1 - (X - 1) ^ p = C (p : R) * l) :
    (X - 1)^(2*p) ∣ X^(2*p) * u + v + 2 * (X - 1)^p * l * f + C (p : R) * l^2 * f := by
  have h0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm : (X - (1 : R[X])).Monic := by simpa using monic_X_sub_C (1 : R)
  apply remove_content h0 (hm.pow _).isPrimitive
  convert dvd_sub (dvd_mul_of_dvd_right hd 2) (dvd_mul_right ((X - 1)^(2*p)) f) using 1
  rw [pow_mul' X 2 p, pow_mul' (X-1) 2 p]
  linear_combination -(X ^ p)^2 * hu - hv -
    (X ^ p - 1 + (X - 1) ^ p + C (p : R) * l) * f * hl

theorem extract_divisibility {a b f u v : R[X]} {d : ℕ}
    (hf : f.IsPrimitive) (hd : f ∣ X^d * (a*b))
    (hu : 2 * a - f = C (p : R) * u) (hv : 2 * b - f = C (p : R) * v) :
    f ∣ X^d * (u*v) := by
  have h0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply remove_content h0 hf
  apply remove_content h0 hf
  convert dvd_add (dvd_mul_of_dvd_right hd 4)
    (dvd_mul_right f (X ^ d * (f - 2 * a - 2 * b))) using 1
  linear_combination -(X ^ d * C (p : R) * v) * hu - (X ^ d * (2*a-f)) * hv

#print axioms lift_blocks
#print axioms derive_log
#print axioms extract_correction
#print axioms extract_divisibility

end ThreeCubesResearch.IX.Residue
