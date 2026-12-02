import PrimeDenominatorForms
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Prescribing congruence classes of prime denominators. When cubing is
bijective on the units modulo M, every invertible residue can be attained.
The analytic prime-values input is stated as a hypothesis. -/

namespace ThreeCubesResearch.PrimeDenominatorClasses

open PrimeDenominatorForms BinaryTangent Polynomial SumOfThreeCubes

/-- The translated-lattice special case of Heath-Brown and Moroz, with the
absence of a fixed prime divisor stated directly for the translated values. -/
def TranslatedPrimeValues : Prop :=
  ∀ a b c d : ℤ, a≠0 → IsCoprime a d → Irreducible (polynomial a b c d) →
    ∀ (M : ℕ) (r s : ℤ), M≠0 →
    (∀ p : ℕ, p.Prime → ∃ x y : ℤ, ¬(p:ℤ) ∣ form a b c d (r+M*x) (s+M*y)) →
    ∀ B : ℕ, ∃ (p : ℕ) (x y : ℤ), p.Prime ∧ B<p ∧ form a b c d (r+M*x) (s+M*y)=p

private theorem at_endpoints {a b c d : ℤ} (hc : IsCoprime a d) (p : ℕ) (hp : p.Prime) :
    ∃ x y : ℤ, ¬(p:ℤ) ∣ form a b c d x y := by
  by_cases ha : (p:ℤ) ∣ a
  · refine ⟨0,1,?_⟩
    simp only [form,zero_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
      zero_add,mul_one]
    exact fun hd => (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).not_isUnit
      (hc.isUnit_of_dvd' ha hd)
  · exact ⟨1,0,by simpa [form] using ha⟩

theorem primitive_unit_value {a b c d : ℤ} (hc : IsCoprime a d) (M : ℕ) (hm : M≠0) :
    ∃ t : ℤ, IsCoprime (M:ℤ) (form a b c d t (1-t)) := by
  let D : ℤ[X] := cubic (C a) (C b) (C c) (C d) X (1-X)
  have ev (t : ℤ) : D.eval t=form a b c d t (1-t) := by simp [D,cubic,form]
  obtain ⟨t,ht⟩ := FlexAvoidance.select D M hm (by
    intro p hp
    by_cases h : (p:ℤ) ∣ a
    · refine ⟨0,?_⟩
      simpa [D,cubic] using (fun hd => (Int.prime_iff_natAbs_prime.2 (by simpa using hp) :
        Prime (p:ℤ)).not_isUnit (hc.isUnit_of_dvd' h hd))
    · exact ⟨1,by simpa [D,cubic] using h⟩)
  exact ⟨t,ev t ▸ ht⟩

private theorem unit_value {a b c d : ℤ} (hc : IsCoprime a d) (M : ℕ) (hm : M≠0) :
    ∃ x y : ℤ, IsCoprime (M:ℤ) (form a b c d x y) := by
  obtain ⟨t,ht⟩ := primitive_unit_value hc M hm
  exact ⟨t,1-t,ht⟩

private theorem homogeneous (a b c d x y k : ℤ) :
    form a b c d (k*x) (k*y)=k^3*form a b c d x y := by unfold form; ring

theorem realize_unit {a b c d : ℤ} (hc : IsCoprime a d) (M : ℕ) (hm : M≠0)
    (hφ : M.totient.Coprime 3) (r : (ZMod M)ˣ) :
    ∃ x y : ℤ, (form a b c d x y : ZMod M) = r := by
  let : NeZero M := ⟨hm⟩
  obtain ⟨u,v,hq⟩ := unit_value hc M hm
  let q := form a b c d u v
  have hqu : IsUnit (q : ZMod M) := (ZMod.coe_int_isUnit_iff_isCoprime ..).2 hq
  obtain ⟨w,hw⟩ := hqu
  have hcard : (Nat.card (ZMod M)ˣ).Coprime 3 := by rwa [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  obtain ⟨s,hs⟩ := (powCoprime (G:=(ZMod M)ˣ) hcard).surjective (r/w)
  change s^3=r/w at hs
  have eqn : (s:ZMod M)^3*(q:ZMod M)=r := by
    rw [← hw]
    have prod : s^3*w=r := by rw [hs]; simp
    exact congrArg (fun u : (ZMod M)ˣ => (u:ZMod M)) prod
  refine ⟨((s:ZMod M).val:ℤ)*u,((s:ZMod M).val:ℤ)*v,?_⟩
  rw [homogeneous]
  simpa [q] using eqn

private theorem no_fixed_on_class {a b c d r s : ℤ} (hc : IsCoprime a d) {M : ℕ}
    (h : IsCoprime (M:ℤ) (form a b c d r s)) (p : ℕ) (hp : p.Prime) :
    ∃ x y : ℤ, ¬(p:ℤ) ∣ form a b c d (r+M*x) (s+M*y) := by
  by_cases hM : p ∣ M
  · refine ⟨0,0,?_⟩
    simpa using (fun hd => (Int.prime_iff_natAbs_prime.2 (by simpa using hp) :
      Prime (p:ℤ)).not_isUnit (h.isUnit_of_dvd' (by exact_mod_cast hM) hd))
  let : Fact p.Prime := ⟨hp⟩
  have hMp : (M:ZMod p)≠0 := by simpa [CharP.cast_eq_zero_iff (ZMod p) p] using hM
  obtain ⟨u,v,huv⟩ := at_endpoints (b:=b) (c:=c) hc p hp
  let lift (x t : ℤ) : ℤ := (((x:ZMod p)-t)/(M:ZMod p)).val
  have eqn (x t : ℤ) : ((t+(M:ℤ)*lift x t:ℤ) : ZMod p)=x := by
    simp [lift, hMp, mul_comm (M:ZMod p)]
  refine ⟨lift u r,lift v s,fun bad => huv ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 bad
  simp only [form,Int.cast_add,Int.cast_pow,Int.cast_mul] at e ⊢
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at eqn
  simpa only [Int.cast_natCast,eqn] using e

/-- Prime values in any unit residue class attained by the form. -/
theorem prime_at_residue (pv : TranslatedPrimeValues) {a b c d : ℤ} (ha : a≠0)
    (hcop : IsCoprime a d) (hirr : Irreducible (polynomial a b c d))
    (M : ℕ) (hm : M≠0) (u v : ℤ) (hu : IsCoprime (M:ℤ) (form a b c d u v)) (B : ℕ) :
    ∃ (p : ℕ) (x y : ℤ), p.Prime ∧ B<p ∧ (p:ZMod M)=form a b c d u v ∧
      form a b c d x y=p := by
  obtain ⟨p,x,y,hp,hl,he⟩ := pv a b c d ha hcop hirr M u v hm (no_fixed_on_class hcop hu) B
  have e := congrArg (Int.castRingHom (ZMod M)) he
  simp [form] at e
  exact ⟨p,u+M*x,v+M*y,hp,hl,by simpa [form] using e.symm,he⟩

/-- Prime values in a prescribed unit class, retaining the integer input
pair that realizes the prime. -/
theorem form_prime_in_class (pv : TranslatedPrimeValues) {a b c d : ℤ} (ha : a≠0)
    (hcop : IsCoprime a d) (hirr : Irreducible (polynomial a b c d))
    (M : ℕ) (hm : M≠0) (hφ : M.totient.Coprime 3) (r : (ZMod M)ˣ) (B : ℕ) :
    ∃ (p : ℕ) (x y : ℤ), p.Prime ∧ B<p ∧ (p:ZMod M)=r ∧ form a b c d x y=p := by
  let : NeZero M := ⟨hm⟩
  obtain ⟨u,v,huv⟩ := realize_unit (b:=b) (c:=c) hcop M hm hφ r
  have hu : IsCoprime (M:ℤ) (form a b c d u v) :=
    (ZMod.coe_int_isUnit_iff_isCoprime ..).1 (huv ▸ r.isUnit)
  obtain ⟨p,x,y,hp,hl,he,hval⟩ := prime_at_residue pv ha hcop hirr M hm u v hu B
  exact ⟨p,x,y,hp,hl,he.trans (by simpa [form] using huv),hval⟩

/-- For every admissible target one can select arbitrarily large prime
denominators in any unit class modulo M, provided 3 is coprime to φ(M)
and the stated analytic prime-values theorem is available. -/
theorem in_class (pv : TranslatedPrimeValues) {n : ℤ}
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (M : ℕ) (hm : M≠0)
    (hφ : M.totient.Coprime 3) (r : (ZMod M)ˣ) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ (p:ZMod M)=r ∧ IsSumOfThreeCubes ((p:ℤ)^3*n) := by
  let : NeZero M := ⟨hm⟩
  by_cases h : IsSumOfThreeCubes n
  · obtain ⟨p,hl,hp,hr⟩ := Nat.forall_exists_prime_gt_and_eq_mod r.isUnit B
    obtain ⟨x,y,z,e⟩ := h
    exact ⟨p,hp,hl,hr,p*x,p*y,p*z,by rw [e]; ring⟩
  obtain ⟨a,b,c,d,ha,hcop,hirr,hrepr⟩ := PrimeDenominatorForms.of_admissible hn h
  obtain ⟨p,x,y,hp,hl,hr,he⟩ := form_prime_in_class pv ha hcop hirr M hm hφ r B
  exact ⟨p,hp,hl,hr,he ▸ hrepr x y⟩

/-- A single target-dependent progression in which only finitely many
denominators can fail to cancel suffices for the full integral target.
The residue class and the threshold can vary with n. -/
theorem cancellation_criterion (pv : TranslatedPrimeValues) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    (∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
      ∃ (M B : ℕ) (r : (ZMod M)ˣ), M≠0 ∧ M.totient.Coprime 3 ∧
        ∀ p : ℕ, p.Prime → B<p → (p:ZMod M)=r →
          IsSumOfThreeCubes ((p:ℤ)^3*n) → IsSumOfThreeCubes n) := by
  constructor
  · intro h n hn
    exact ⟨1,0,1,one_ne_zero,by decide,fun _ _ _ _ _ => (h n).2 hn⟩
  intro hc n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun hn => ?_⟩
  obtain ⟨M,B,r,hm,hφ,desc⟩ := hc n hn
  obtain ⟨p,hp,hl,hr,h⟩ := in_class pv hn M hm hφ r B
  exact desc p hp hl hr h

end ThreeCubesResearch.PrimeDenominatorClasses
