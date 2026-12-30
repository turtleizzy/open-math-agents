import Dec30IXWrapBlocks

/-! Lifting a short overhang modulo p and recovering the extra root factor. -/
namespace ThreeCubesResearch.IX.Wrap

open Polynomial
open ThreeCubesResearch.IX.Residue

variable {R : Type*} [CommRing R] {p h : ℕ} [Fact p.Prime]

theorem lift_wrap (hp3 : 3 < p) (hh : 0 < h) (hh' : h ≤ p) (hp : ¬IsUnit (p : R)) {a b f : R[X]} (da : a.natDegree < p+h)
    (db : b.natDegree < p) (df : f.natDegree < p)
    (ca : X^h ∣ a) (cf : X^h ∣ f)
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
  have ca' := Polynomial.map_dvd g ca
  have cf' := Polynomial.map_dvd g cf
  simp only [Polynomial.map_pow, map_X] at ca' cf'
  obtain ⟨hu,hv⟩ := first_wrap hp3 hh hh'
    (lt_of_le_of_lt natDegree_map_le da) (lt_of_le_of_lt natDegree_map_le db)
    (lt_of_le_of_lt natDegree_map_le df) ca' cf' h'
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

theorem correction_cost {a f u : R[X]} (da : a.natDegree < p+h) (df : f.natDegree < p)
    (hu : 2 * a - f = C (p : R) * u) : u.natDegree < p+h := by
  have h0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← natDegree_C_mul (p:=u) h0, ← hu, two_mul]
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
    (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt da da)) (by omega))

variable [IsGCDMonoid R]

theorem extra_factor {a b f u : R[X]} {d : ℕ}
    (hf : f.IsPrimitive)
    (hb : (X-1)^h ∣ b)
    (hd : f*(X-1)^h ∣ X^d * (a*b))
    (hu : 2 * a - f = C (p : R) * u) :
    f*(X-1)^h ∣ X^d * (u*b) := by
  have h0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm : (X - (1 : R[X])).Monic := by simpa using monic_X_sub_C (1 : R)
  let : NormalizedGCDMonoid R := Classical.choice inferInstance
  apply remove_content h0 (hf.mul (hm.pow h).isPrimitive)
  have h1 := dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl f) hb) (X^d)
  convert dvd_sub (dvd_mul_of_dvd_right hd 2) h1 using 1
  linear_combination -(X^d*b)*hu

omit [IsDomain R] [CharZero R] [IsGCDMonoid R] in
theorem extra_reduction {K : Type*} [Field K] {f b u : K[X]} {d : ℕ}
    (hf : f ≠ 0) (he : 2*b=f)
    (hb : (X-1)^h ∣ b)
    (hd : f*(X-1)^h ∣ X^d*(u*b)) :
    (X-1)^h ∣ u ∧ (X-1)^h ∣ f := by
  have hc : IsCoprime (X-(1:K[X])) X := ⟨-1, 1, by ring⟩
  refine ⟨(hc.pow (m:=h) (n:=d)).dvd_of_dvd_mul_left ?_, he ▸ dvd_mul_of_dvd_right hb 2⟩
  apply (mul_dvd_mul_iff_left hf).mp
  convert dvd_mul_of_dvd_right hd 2 using 1
  linear_combination -(X^d*u)*he

#print axioms lift_wrap
#print axioms correction_cost
#print axioms extra_factor
#print axioms extra_reduction

end ThreeCubesResearch.IX.Wrap

namespace ThreeCubesResearch.IX.Wrap

open Polynomial IsLocalRing
open ThreeCubesResearch.IX.Residue

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [CharZero R] [IsGCDMonoid R]
  {p h : ℕ} [Fact p.Prime]

/-- An overhang up to h−1 is forbidden in the presence of h copies of
the contact root in the outer product after removing the middle form. -/
theorem no_wrap_local (hp : 3 < p) (hp' : ¬IsUnit (p : R))
    (hh : 0 < h) (hh' : h ≤ p) {a b f : R[X]} {d : ℕ}
    (da : a.natDegree < p+h) (db : b.natDegree < p-1) (df : f.natDegree < p-1)
    (ca : X^h ∣ a) (cf : X^h ∣ f)
    (h0 : a.map (residue R) ≠ 0 ∨ b.map (residue R) ≠ 0 ∨ f.map (residue R) ≠ 0)
    (hb : (X-1)^h ∣ b) (hdiv : f.IsPrimitive → f*(X-1)^h ∣ X^d * (a*b))
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f) : False := by
  obtain ⟨u,v,l,hu,hv,hl⟩ := lift_wrap hp hh hh' hp' da (by omega) (by omega) ca cf hd
  obtain ⟨hf,htwo⟩ := nonzero_middle (by omega) hp' h0 hu hv
  have hf' := primitive_of_reduction hf
  have hq : residue R (p : R) = 0 := not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp hp')
  let : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [← map_natCast (residue R), hq])
  have h1 := Polynomial.map_dvd (residue R) (extract_divisibility hf'
    ((dvd_mul_right _ _).trans (hdiv hf')) hu hv)
  have h2 := Polynomial.map_dvd (residue R) (extract_correction hd hu hv hl)
  have h3 := Polynomial.map_dvd (residue R) (extra_factor hf' hb (hdiv hf') hu)
  have h4 := Polynomial.map_dvd (residue R) hb
  have h5 := congrArg (Polynomial.map (residue R)) hv
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_ofNat, map_C, hq, map_zero,
    zero_mul, add_zero, sub_eq_zero] at h1 h2 h3 h4 h5
  obtain ⟨h6,h7⟩ := extra_reduction hf h5 h4 h3
  refine no_wrap_correction hh hh' htwo hf
    (lt_of_le_of_lt natDegree_map_le (correction_cost da (by omega) hu))
    (lt_of_le_of_lt natDegree_map_le (cost_correction db df hv))
    (lt_of_le_of_lt natDegree_map_le df) h6 h7 h1 ?_ h2
  rw [derivative_map, derive_log hl]
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]

#print axioms no_wrap_local

end ThreeCubesResearch.IX.Wrap
