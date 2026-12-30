import Dec30IXResidueDeriv

/-! Two equal blocks in characteristic p and their first correction. -/
namespace ThreeCubesResearch.IX.Residue

open Polynomial

section blocks

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ}

/-- Works over the possibly nonreduced quotient modulo p. -/
theorem short_block {a : R[X]} (ha : a.natDegree < p)
    (hd : (X - 1)^p ∣ a) : a = 0 := by
  obtain ⟨b,rfl⟩ := hd
  by_cases hb : b = 0
  · simp [hb]
  have hm : (X - (1 : R[X])).Monic := by simpa using monic_X_sub_C (1 : R)
  have h1 : (X - (1 : R[X])).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : R)
  rw [(hm.pow p).natDegree_mul' hb, hm.natDegree_pow, h1] at ha
  omega

theorem two_blocks {a b c : R[X]} (ha : a.natDegree < p)
    (hd : (X - 1)^(2*p) ∣ a + (X - 1)^p * b + (X - 1)^(2*p) * c) :
    a = 0 ∧ (X - 1)^p ∣ b := by
  have he : (X - 1)^(2*p) ∣ a + (X - 1)^p * b := by
    simpa using dvd_sub hd (dvd_mul_right ((X - 1)^(2*p)) c)
  have hz : a = 0 := short_block ha (by
    have h' := (pow_dvd_pow (X - (1 : R[X])) (show p ≤ 2*p by omega)).trans he
    simpa using dvd_sub h' (dvd_mul_right ((X - 1)^p) b))
  rw [hz, zero_add, two_mul, pow_add] at he
  have hm : (X - (1 : R[X])).Monic := by simpa using monic_X_sub_C (1 : R)
  obtain ⟨q,hq⟩ := he
  rw [mul_assoc] at hq
  exact ⟨hz, q, (isRegular_iff_mem_nonZeroDivisors.mpr (hm.pow p).mem_nonZeroDivisors).1 hq⟩

variable [Fact p.Prime] [CharP R p]

omit [Nontrivial R] in
theorem x_pow_frob : (X : R[X])^p = 1 + (X - 1)^p := by
  rw [sub_pow_char, one_pow]
  ring

theorem first_blocks {a b f : R[X]} (da : a.natDegree < p)
    (db : b.natDegree < p) (df : f.natDegree < p)
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f) :
    2 * a - f = 0 ∧ 2 * b - f = 0 := by
  obtain ⟨hu,hv⟩ := two_blocks (a := a + b - f) (b := 2*a-f) (c := a)
    (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt da db)) df)) (by
        convert hd using 1
        rw [pow_mul' X 2 p, x_pow_frob (p:=p)]
        ring)
  have hz := short_block (a:=2*a-f) (p:=p) (by
    rw [two_mul]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt da da)) df)) hv
  exact ⟨hz, by linear_combination 2 * hu - hz⟩

end blocks

section correction

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem second_blocks {u v f l : F[X]} (du : u.natDegree < p)
    (dv : v.natDegree < p) (htwo : (2 : F) ≠ 0)
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * u + v + 2 * (X - 1)^p * l * f) :
    v = -u ∧ (X - 1)^p ∣ u + l * f := by
  obtain ⟨hu,hv⟩ := two_blocks (a := u + v) (b := 2 * (u + l * f)) (c := u)
    (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt du dv)) (by
      convert hd using 1
      rw [pow_mul' X 2 p, x_pow_frob (p:=p)]
      ring)
  have hunit : IsUnit (2 : F[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr htwo).map C
  refine ⟨by linear_combination hu, hv.trans ?_⟩
  simpa only [one_mul] using mul_dvd_mul (hunit.dvd : (2 : F[X]) ∣ 1) (dvd_refl (u + l * f))

theorem log_derivative {l : F[X]}
    (hl : derivative l = X^(p-1) - (X - 1)^(p-1)) :
    (X - 1)^(p-1) ∣ 1 - X * derivative l := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have h0 := x_pow_frob (R:=F) (p:=p)
  rw [← Nat.sub_add_cancel hp, pow_succ, pow_succ] at h0
  exact ⟨1, by rw [hl]; linear_combination -h0⟩

theorem no_first_correction {u v f l : F[X]} {d : ℕ}
    (htwo : (2 : F) ≠ 0) (hf : f ≠ 0)
    (du : u.natDegree < p-1) (dv : v.natDegree < p-1) (df : f.natDegree < p-1)
    (hdiv : f ∣ X^d * (u*v))
    (hl : derivative l = X^(p-1) - (X - 1)^(p-1))
    (hd : (X - 1)^(2*p) ∣ X^(2*p) * u + v + 2 * (X - 1)^p * l * f) : False := by
  obtain ⟨rfl',hcor⟩ := second_blocks (by omega) (by omega) htwo hd
  rw [rfl', mul_neg, mul_neg, dvd_neg, ← sq] at hdiv
  exact no_truncated_log (Fact.out : p.Prime).two_le hf hdiv hcor
    (log_derivative hl) df du

#print axioms first_blocks
#print axioms no_first_correction

end correction

end ThreeCubesResearch.IX.Residue
