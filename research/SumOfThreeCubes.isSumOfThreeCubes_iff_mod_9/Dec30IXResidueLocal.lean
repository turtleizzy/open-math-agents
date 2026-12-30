import Dec30IXResidueLift

/-! The three-block test in mixed characteristic. -/
namespace ThreeCubesResearch.IX.Residue

open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ}

theorem primitive_of_reduction {f : R[X]} (h : f.map (residue R) ≠ 0) : f.IsPrimitive := by
  intro c hc
  rw [← residue_ne_zero_iff_isUnit]
  intro hz
  obtain ⟨w,hw⟩ := hc
  apply h
  rw [hw, Polynomial.map_mul, map_C, hz, map_zero, zero_mul]

variable [Fact p.Prime]

theorem nonzero_middle (hp : 2 < p) (hp' : ¬IsUnit (p : R))
    {a b f u v : R[X]} (h : a.map (residue R) ≠ 0 ∨ b.map (residue R) ≠ 0 ∨
      f.map (residue R) ≠ 0)
    (hu : 2 * a - f = C (p : R) * u) (hv : 2 * b - f = C (p : R) * v) :
    f.map (residue R) ≠ 0 ∧ (2 : ResidueField R) ≠ 0 := by
  have hp0 : residue R (p : R) = 0 := by
    exact not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp hp')
  let : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [← map_natCast (residue R), hp0])
  have ht : (2 : ResidueField R) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff (ResidueField R) p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  refine ⟨?_,ht⟩
  intro hz
  have h2 : (2 : (ResidueField R)[X]) ≠ 0 := by
    simpa only [map_ofNat] using (C_ne_zero.mpr ht)
  have aux (x y : R[X]) (he : 2 * x - f = C (p : R) * y) : x.map (residue R) = 0 := by
    have hh := congrArg (Polynomial.map (residue R)) he
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, hz, sub_zero,
      Polynomial.map_mul, map_C, hp0, map_zero, zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left h2
  exact h.elim (fun h => h (aux a u hu)) (fun h' => h'.elim (fun h => h (aux b v hv)) (· hz))

variable [IsDomain R] [CharZero R] [IsGCDMonoid R]

/-- The input divisibility is only needed if f has a unit coefficient. -/
theorem no_three_blocks_local (hp : 2 < p) (hp' : ¬IsUnit (p : R))
    {a b f : R[X]} {d : ℕ}
    (da : a.natDegree < p-1) (db : b.natDegree < p-1) (df : f.natDegree < p-1)
    (h : a.map (residue R) ≠ 0 ∨ b.map (residue R) ≠ 0 ∨ f.map (residue R) ≠ 0)
    (hdiv : f.IsPrimitive → f ∣ X^d * (a*b))
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f) : False := by
  obtain ⟨u,v,l,hu,hv,hl⟩ :=
    lift_blocks hp' (by omega) (by omega) (by omega) hd
  obtain ⟨hf,htwo⟩ := nonzero_middle hp hp' h hu hv
  have hf' := primitive_of_reduction hf
  have h0 : residue R (p : R) = 0 := not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp hp')
  let : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [← map_natCast (residue R), h0])
  have h1 := Polynomial.map_dvd (residue R) (extract_divisibility hf' (hdiv hf') hu hv)
  have h2 := Polynomial.map_dvd (residue R) (extract_correction hd hu hv hl)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_ofNat, map_C, h0, map_zero,
    zero_mul, add_zero] at h1 h2
  refine no_first_correction htwo hf (lt_of_le_of_lt natDegree_map_le (cost_correction da df hu))
    (lt_of_le_of_lt natDegree_map_le (cost_correction db df hv))
    (lt_of_le_of_lt natDegree_map_le df) h1 ?_ h2
  rw [derivative_map, derive_log hl]
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]

#print axioms no_three_blocks_local

end ThreeCubesResearch.IX.Residue
