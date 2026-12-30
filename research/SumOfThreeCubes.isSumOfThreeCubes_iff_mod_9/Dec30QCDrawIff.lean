import Dec30QCDrawLimit

/-! Exact admissibility and selection at a single modulus. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

open Finset

variable {m : ℤ} {C β σ : ℝ} {M q : ℕ} {T : Fin M → ℕ → Vec}

theorem row_mod9 {V : ℕ → Vec} (h : Kit.Row m Set.univ V) :
    ¬(m≡4 [ZMOD 9] ∨ m≡5 [ZMOD 9]) := by
  have hit : ((9:ℕ):ℤ) ∣ cube (V 3)-m := h.1 3 ⟨by decide,fun _ _ => trivial⟩
  have e : (m:ZMod 9) = (cube (V 3):ZMod 9) :=
    (ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr hit)
  have a : ∀ x y z : ZMod 9, x^3+y^3+z^3 ≠ 4 ∧ x^3+y^3+z^3 ≠ 5 := by decide
  have f : (m:ZMod 9) ≠ 4 ∧ (m:ZMod 9) ≠ 5 := by
    rw [e]
    simpa [cube] using a (V 3 0) (V 3 1) (V 3 2)
  rintro (g|g)
  · apply f.1
    simpa using (ZMod.intCast_eq_intCast_iff m 4 9).mpr g
  apply f.2
  simpa using (ZMod.intCast_eq_intCast_iff m 5 9).mpr g

theorem family_iff (nz : m ≠ 0) (p : 0 < M)
    (hb : 0 ≤ β) (hs : 0 < σ) (ht : σ+3*β < 2) :
    (∃ C T, Family m M β σ C T) ↔ ¬(m≡4 [ZMOD 9] ∨ m≡5 [ZMOD 9]) := by
  constructor
  · rintro ⟨_,_,h⟩
    exact row_mod9 (h.row ⟨0,p⟩)
  exact fun h => families ⟨nz,h⟩ M hb hs ht

theorem Family.any (h : Family m M β σ C T) (hq : 0 < q)
    (I : Finset (Fin M)) (ne : I.Nonempty) (high : (q:ℝ)^((I.card:ℝ)*σ) ≥ rad q) :
    ∃ i ∈ I, Guard C β q (T i q) := by
  by_contra! bad
  have e := h.gap I ne (fun _ => q) (fun i f => ⟨hq,bad i f⟩)
  unfold Gap at e
  simp only [prod_const,Nat.cast_pow] at e
  have d : rad (q^I.card) ∣ rad q := by
    apply prod_dvd_prod_of_subset
    intro p f
    obtain ⟨pr,b,_⟩ := Nat.mem_primeFactors.mp f
    exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow b,hq.ne'⟩
  rw [Real.rpow_natCast_mul (by positivity)] at high
  exact e.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd (rad_pos q) d)).trans high)

theorem Family.pointwise (h : Family m M β σ C T) (p : 0 < M) (k : 1 ≤ (M:ℝ)*σ) :
    ∀ q : ℕ, 0 < q → ∃ i, Guard C β q (T i q) := by
  intro q hq
  have e : (q:ℝ)^((univ : Finset (Fin M)).card * (σ:ℝ)) ≥ rad q := by
    rw [card_univ,Fintype.card_fin]
    exact (Nat.cast_le.mpr (rad_le hq)).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (one hq) k)
  obtain ⟨i,_,g⟩ := h.any hq univ ⟨⟨0,p⟩,mem_univ _⟩ e
  exact ⟨i,g⟩

#print axioms family_iff
#print axioms Family.any
#print axioms Family.pointwise

end Draw

end ThreeCubesResearch.QC
