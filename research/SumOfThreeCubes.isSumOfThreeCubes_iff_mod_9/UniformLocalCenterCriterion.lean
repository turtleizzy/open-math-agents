import UniformLocalDirections
import PrimitiveCubicValues

/-! Finite local conditions at a single center imply the prime-denominator
assertion for every size bound, with only the translated binary-cubic
prime-values statement as an analytic input. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath TangentLifts PrimeDenominatorClasses

/-- One center with unit denominator at all prescribed places and with
the required finite tangent values. No occurrence of primes produced by
a binary cubic is assumed. -/
def HasLocalCenter (n : ℤ) (M : ℕ) (e : ℤ) : Prop :=
  ∃ (P : Point ℤ) (g : ℕ), On n P ∧ 1<(P 3).natAbs ∧ IsCoprime (6*(M:ℤ)) (P 3) ∧
    P 0≠0 ∧ P 0^2≠P 1^2 ∧ P 0^2≠P 2^2 ∧ P 1^2≠P 2^2 ∧ PrimitiveNumerators P ∧
    (∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc)) ∧ (g=1 ∨ g=3) ∧
    ∀ p : ℕ, p.Prime → p∣6*M → Admits n P g e (if p=3 then g*9 else p)

private theorem factor {a b c : ℤ} (hd : a∣b) (h : IsCoprime b c) : IsCoprime a c := by
  obtain ⟨k,rfl⟩ := hd
  exact h.of_mul_left_left

theorem cone_pencil_from_local_center {n : ℤ} {M : ℕ} (hm : M≠0)
    {r e : ℤ} (he : IsCoprime (6*(M:ℤ)) e)
    (heM : (e:ZMod M)=r) (center : HasLocalCenter n M e) :
    HasConePencil n M r := by
  obtain ⟨P,g,hp,hd,h6M,h0,h01,h02,h12,prim,hc,hg,hl⟩ := center
  have g0 : g≠0 := by omega
  have g6 : g∣6 := by rcases hg with rfl|rfl <;> decide
  have gM : (g:ℤ)∣6*(M:ℤ) := (show (g:ℤ)∣6 by exact_mod_cast g6).trans (dvd_mul_right _ _)
  have m0 : g*(6*M)≠0 := Nat.mul_ne_zero g0 (Nat.mul_ne_zero (by decide) hm)
  have support (p : ℕ) (hp : p.Prime) (h : p∣g*(6*M)) : p∣6*M :=
    (hp.dvd_mul.1 h).elim (fun d => (d.trans g6).trans (dvd_mul_right _ _)) id
  have ce : IsCoprime ((g*(6*M):ℕ):ℤ) e := by
    push_cast
    exact (factor gM he).mul_left he
  obtain ⟨U,hU,hu3,hUd⟩ := of_local prim hg m0 ce (fun p hp d => hl p hp (support p hp d))
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (n:=(P 3).natAbs) (by omega)
  have qD : (q:ℤ)∣P 3 := Int.natCast_dvd.2 qd
  have qcop : q.Coprime (g*(6*M)) := hq.coprime_iff_not_dvd.2 (by
    intro d
    have dz : (q:ℤ)∣6*(M:ℤ) := by exact_mod_cast support q hq d
    exact (Int.prime_iff_natAbs_prime.2 (by simpa using hq) : Prime (q:ℤ)).not_isUnit
      (h6M.isUnit_of_dvd' dz qD))
  have pd : P 3≠0 := by rintro z; rw [z] at hd; simp at hd
  exact cone_pencil_of_center_residue hm he.of_mul_left_left heM P hp pd h0 h01 h02 h12 prim hc g hg
    (factor gM h6M) hq qD qcop U hU hu3 hUd

theorem pencil_from_local_center {n : ℤ} {M : ℕ} (hm : M≠0)
    {r e : ℤ} (he : IsCoprime (6*(M:ℤ)) e)
    (heM : (e:ZMod M)=r) (center : HasLocalCenter n M e) :
    HasPencil n M r :=
  (cone_pencil_from_local_center hm he heM center).forget

theorem from_local_center (pv : TranslatedPrimeValues) {n : ℤ} {M : ℕ} (hm : M≠0)
    {r e : ℤ} (hr : IsCoprime (M:ℤ) r) (he : IsCoprime (6*(M:ℤ)) e)
    (heM : (e:ZMod M)=r) (center : HasLocalCenter n M e) (L : ℕ) :
    Conclusion n M r L := by
  exact primes_of_pencil pv hm hr (pencil_from_local_center hm he heM center) L

/-- The precise uniform sufficient criterion. For nonzero admissible
targets the remaining algebraic input is the center in the definition
above, at a single finite set of residue fields and at 9 or 27. -/
theorem all_targets_of_local_centers (pv : TranslatedPrimeValues)
    (centers : ∀ n : ℤ, n≠0 → ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) →
      ∀ (M : ℕ), M≠0 → ∀ e : ℤ, IsCoprime (6*(M:ℤ)) e → HasLocalCenter n M e)
    {n : ℤ} (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) {M : ℕ} (hm : M≠0)
    {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) : Conclusion n M r L := by
  by_cases hz : n=0
  · subst n; exact zero_target hm hr L
  obtain ⟨e,he,hr'⟩ := PrimitiveCubicValues.unit_lift (N:=6*M) (Nat.mul_ne_zero (by decide) hm)
    (dvd_mul_left M 6) hr
  push_cast at he
  have heM : (e:ZMod M)=r := (ZMod.intCast_eq_intCast_iff ..).2 hr'
  exact from_local_center pv hm hr he heM (centers n hz hn M hm e he) L

#print axioms from_local_center
#print axioms all_targets_of_local_centers
end ThreeCubesResearch.UniformPrimeProgressions
