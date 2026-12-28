import Dec27CRMixedField

/-! The CRT argument for any congruence-preserving map of two variables. -/
namespace ThreeCubesResearch.CRMixed

open GUCone.Approx

def Respects (f : ℤ → ℤ → ℤ) : Prop :=
  ∀ {M x y u v : ℤ}, x ≡ u [ZMOD M] → y ≡ v [ZMOD M] → f x y ≡ f u v [ZMOD M]

def LocalPairs (f : ℤ → ℤ → ℤ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ x y : ℤ, f x y ≡ n [ZMOD (p:ℤ)^k] ∧
    ((p:ℤ)∣x → ¬(p:ℤ)∣y)

structure Row (f : ℤ → ℤ → ℤ) (n M x y : ℤ) : Prop where
  eq : f x y ≡ n [ZMOD M]
  pin : ∀ p : ℕ, p.Prime → (p:ℤ)∣M → (p:ℤ)∣x → ¬(p:ℤ)∣y

variable {f : ℤ → ℤ → ℤ} {M n x y u v : ℤ}

theorem Row.shift (h : Row f n M x y) (hf : Respects f) (e : u ≡ x [ZMOD M])
    (g : v ≡ y [ZMOD M]) : Row f n M u v := by
  refine ⟨(hf e g).trans h.eq,?_⟩
  intro p hp dv du dw
  exact h.pin p hp dv (by simpa using dvd_add du (e.of_dvd dv).dvd)
    (by simpa using dvd_add dw (g.of_dvd dv).dvd)

theorem LocalPairs.row (h : LocalPairs f n) (hf : Respects f) (M : ℕ) (hm : M≠0) :
    ∃ x y, Row f n M x y := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one =>
    refine ⟨0,0,⟨by simp [Int.modEq_iff_dvd],?_⟩⟩
    intro p hp dv
    exact ((Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_of_dvd_one (by simpa using dv))).elim
  | prime_pow p k hp hk =>
    obtain ⟨a,b,e,v⟩ := h p hp k
    rw [Nat.cast_pow]
    refine ⟨a,b,⟨e,?_⟩⟩
    intro q hq dv
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (show q∣p^k by exact_mod_cast dv))
    subst q
    exact v
  | coprime r s hr hs cp ihr ihs =>
    obtain ⟨a,b,g⟩ := ihr (by omega)
    obtain ⟨c,d,l⟩ := ihs (by omega)
    obtain ⟨u,e,t⟩ := NormLift.crt cp.isCoprime a c
    obtain ⟨v,e',t'⟩ := NormLift.crt cp.isCoprime b d
    have z := g.shift hf e.symm e'.symm
    have w := l.shift hf t.symm t'.symm
    rw [Nat.cast_mul]
    refine ⟨u,v,⟨NormLift.combine cp.isCoprime z.eq w.eq,?_⟩⟩
    intro p hp dv
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv).elim (z.pin p hp) (w.pin p hp)

theorem Row.large (h : Row f n M x y) (hf : Respects f) (hm : 0<M) (H : ℤ) :
    ∃ u v : ℤ, H<u ∧ H<v ∧ IsCoprime u v ∧ f u v ≡ n [ZMOD M] := by
  obtain ⟨u,e,s⟩ := ResidualTransfer.large_lift x M (|H|) hm
  have hu := lt_of_le_of_lt (abs_nonneg _) s
  obtain ⟨w,t,l⟩ := avoid hu.ne' y M
  obtain ⟨v,g,hv⟩ := ResidualTransfer.large_lift w (M*u) H (mul_pos hm hu)
  have a := h.shift hf e (t.symm.trans (g.symm.of_dvd (dvd_mul_right _ _))).symm
  refine ⟨u,v,lt_of_le_of_lt (le_abs_self _) s,hv,?_,a.eq⟩
  apply CRSplit.coprime_of_prime
  intro p hp du dv
  by_cases dm : (p:ℤ)∣M
  · exact a.pin p hp dm du dv
  apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
  apply l p (CRSplit.cp_cast hp (CRSplit.cast_ne dm)).symm du
  simpa using dvd_add dv (g.of_dvd (dvd_mul_of_dvd_right du M)).dvd

theorem LocalPairs.combine (h : LocalPairs f n) (hf : Respects f) (M : ℕ)
    (hm : 0<M) (H : ℤ) :
    ∃ u v : ℤ, H<u ∧ H<v ∧ IsCoprime u v ∧ f u v ≡ n [ZMOD M] := by
  obtain ⟨_,_,r⟩ := h.row hf M hm.ne'
  exact r.large hf (by exact_mod_cast hm) H

#print axioms LocalPairs.combine
end ThreeCubesResearch.CRMixed
