import TangentResidueNine
import CubicCancellation

/-! Completing a prescribed tangent endpoint to reduced prime denominators. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath TangentPencil PrimeDenominatorForms PrimeDenominatorClasses

/-- At a nonflex infinity reduction, this direction preserves at least
one numerator as a unit while its denominator vanishes. -/
theorem auxiliary_direction {K : Type*} [Field K] (n : K) (P : Point K)
    (hp : On n P) (hd : P 3=0) (h0 : P 0≠0) (h1 : P 1≠0) (h2 : P 2≠0)
    (h3 : (3:K)≠0) :
    let U : Point K := ![P 1^2,-P 0^2,0,0]
    mix n P U=0 ∧ third n P U 3=0 ∧ ∃ i : Fin 3, third n P U i.castSucc≠0 := by
  intro U
  have hP : P 0^3+P 1^3+P 2^3=0 := by simpa [On,hd] using hp
  have hm : mix n U P= -(P 0*P 1*(P 2)^3) := by
    simp [U,mix]
    linear_combination (P 0*P 1)*hP
  refine ⟨by simp [U,mix]; ring,by simp [U,third,hd],?_⟩
  by_cases hf : surface n U=0
  · refine ⟨0,?_⟩
    change surface n U*P 0-3*mix n U P*(P 1)^2≠0
    rw [hf,hm]
    simpa using mul_ne_zero (mul_ne_zero h3 (mul_ne_zero (mul_ne_zero h0 h1) (pow_ne_zero 3 h2)))
      (pow_ne_zero 2 h1)
  · exact ⟨2,by simpa [third,U] using mul_ne_zero hf h2⟩

private theorem one_bound (A B C D : Point ℤ) (i : Fin 3) (ha : A 3≠0)
    (cop : IsCoprime (CubicCancellation.coordinates A B C D 3)
      (CubicCancellation.coordinates A B C D i.castSucc)) :
    ∃ R : ℤ, R≠0 ∧ ∀ u v k : ℤ, IsCoprime u v → k∣atBinary A B C D u v 3 →
        k∣atBinary A B C D u v i.castSucc → k∣R := by
  let e : Fin 4 → Fin 4 := ![i.castSucc,i.castSucc,i.castSucc,3]
  have c (j : Fin 3) :
      IsCoprime (CubicCancellation.coordinates (A ∘ e) (B ∘ e) (C ∘ e) (D ∘ e) 3)
        (CubicCancellation.coordinates (A ∘ e) (B ∘ e) (C ∘ e) (D ∘ e) j.castSucc) := by
    fin_cases j <;> exact cop
  obtain ⟨R,hR,bound⟩ := CubicCancellation.bound_of_coordinates
    (A ∘ e) (B ∘ e) (C ∘ e) (D ∘ e) ha c
  exact ⟨R,hR,fun u v k h hD hN => bound u v k h hD 0 hN⟩

/-- An integral tangent pencil with a fixed resultant bounding common
divisors of its cubic denominator and one specified numerator. -/
def PencilAt (n : ℤ) (M : ℕ) (r : ℤ) (A : Point ℤ) : Prop :=
  ∃ (B C D : Point ℤ) (i : Fin 3) (R : ℤ), A 3≠0 ∧ IsCoprime (A 3) (D 3) ∧
    Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)) ∧
    (∀ x y : ℤ, On n (atBinary A B C D x y)) ∧ ((A 3:ℤ):ZMod M)=r ∧ R≠0 ∧
    ∀ u v k : ℤ, IsCoprime u v → k∣atBinary A B C D u v 3 → k∣atBinary A B C D u v i.castSucc → k∣R

def HasPencil (n : ℤ) (M : ℕ) (r : ℤ) : Prop :=
  ∃ A, PencilAt n M r A

/-- A primitive endpoint retained at every prime whose cube divides the target. -/
def HasConePencil (n : ℤ) (M : ℕ) (r : ℤ) : Prop :=
  ∃ A, PencilAt n M r A ∧ ∀ p : ℕ, p.Prime → (p:ℤ)^3∣n → ¬(p:ℤ)∣A 3 →
    ∃ i : Fin 3, ¬(p:ℤ)∣A i.castSucc

theorem HasConePencil.forget {n r : ℤ} {M : ℕ} (family : HasConePencil n M r) :
    HasPencil n M r := by
  obtain ⟨A,pencil,_⟩ := family
  exact ⟨A,pencil⟩

theorem pencil_at_tangent {n g h : ℤ} {P U A : Point ℤ}
    (hp : On n P) (hd : P 3≠0) (hp0 : P 0≠0) (h01 : P 0^2≠P 1^2)
    (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2) (hprim : TangentLifts.PrimitiveNumerators P)
    (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (hU : mix n P U=0) (hu3 : U 3=0) (hF : surface n U≠0) (hgh : g*h=6)
    (hA : third n P U=scale g A) (hA6 : IsCoprime (A 3) 6)
    (hres : ∃ i : Fin 3, ¬ A 3 ∣ A i.castSucc)
    {M : ℕ} {r : ℤ} (hclass : (A 3:ZMod M)=r) :
    PencilAt n M r A := by
  obtain ⟨i,hi⟩ := hres
  obtain ⟨B,C,D,ha,hcop,hirr,hon⟩ := TangentResidueNine.complete hp hd hp0 h01 h02 h12
    hprim hc hU hu3 hF hgh hA hA6
  have hsep : A i.castSucc*D 3≠A 3*D i.castSucc := by
    intro e
    exact hi (hcop.dvd_of_dvd_mul_right (e ▸ dvd_mul_right _ _))
  obtain ⟨R,hR,bd⟩ := one_bound A B C D i ha (CubicCancellation.endpoint_coprime ha hcop hirr hsep)
  exact ⟨B,C,D,i,R,ha,hcop,hirr,hon,hclass,hR,bd⟩

theorem pencil_of_tangent {n g h : ℤ} {P U A : Point ℤ}
    (hp : On n P) (hd : P 3≠0) (hp0 : P 0≠0) (h01 : P 0^2≠P 1^2)
    (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2) (hprim : TangentLifts.PrimitiveNumerators P)
    (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (hU : mix n P U=0) (hu3 : U 3=0) (hF : surface n U≠0) (hgh : g*h=6)
    (hA : third n P U=scale g A) (hA6 : IsCoprime (A 3) 6)
    (hres : ∃ i : Fin 3, ¬ A 3 ∣ A i.castSucc)
    {M : ℕ} {r : ℤ} (hclass : (A 3:ZMod M)=r) :
    HasPencil n M r := ⟨A,pencil_at_tangent hp hd hp0 h01 h02 h12 hprim hc hU hu3 hF hgh hA hA6 hres hclass⟩

theorem primes_of_pencil (pv : TranslatedPrimeValues) {n r : ℤ} {M : ℕ} (hM : M≠0)
    (hr : IsCoprime (M:ℤ) r) (family : HasPencil n M r) (L : ℕ) :
    ∃ (p : ℕ) (W : Point ℤ), p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧ W 3=(p:ℤ) ∧
      On n W ∧ ∃ i : Fin 3, ¬ (p:ℤ)∣W i.castSucc := by
  obtain ⟨A,B,C,D,i,R,ha,hcop,hirr,hon,hclass,hR,bd⟩ := family
  have hu : IsCoprime (M:ℤ) (form (A 3) (B 3) (C 3) (D 3) 1 0) := by
    simp only [form,one_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_one,mul_zero,
      add_zero]
    apply (ZMod.coe_int_isUnit_iff_isCoprime ..).1
    rw [hclass]
    exact (ZMod.coe_int_isUnit_iff_isCoprime ..).2 hr
  obtain ⟨p,u,v,pr,hl,cl,e⟩ := prime_at_residue pv ha hcop hirr M hM 1 0 hu (max L R.natAbs)
  let W := atBinary A B C D u v
  have wd : W 3=(p:ℤ) := e
  refine ⟨p,W,pr,(le_max_left _ _).trans_lt hl,?_,wd,hon u v,i,?_⟩
  · simpa [form] using cl.trans (by simpa [form] using hclass)
  · intro bad
    have dv := bd u v p (CubicCancellation.prime_parameters pr e) (wd ▸ dvd_refl _) bad
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hl))
      (Nat.le_of_dvd (Int.natAbs_pos.2 hR) (Int.natCast_dvd.1 dv))

/-- A prescribed primitive tangent endpoint in the desired unit class
suffices for an actual reduced prime denominator, whether or not the
integer target already has an integral representation. -/
theorem reduced_primes (pv : TranslatedPrimeValues) {n g h : ℤ} {P U A : Point ℤ}
    (hp : On n P) (hd : P 3≠0) (hp0 : P 0≠0) (h01 : P 0^2≠P 1^2)
    (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2) (hprim : TangentLifts.PrimitiveNumerators P)
    (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (hU : mix n P U=0) (hu3 : U 3=0) (hF : surface n U≠0) (hgh : g*h=6)
    (hA : third n P U=scale g A) (hA6 : IsCoprime (A 3) 6)
    (hres : ∃ i : Fin 3, ¬ A 3 ∣ A i.castSucc)
    {M : ℕ} (hM : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (hclass : (A 3:ZMod M)=r) (L : ℕ) :
    ∃ (p : ℕ) (W : Point ℤ), p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧ W 3=(p:ℤ) ∧
      On n W ∧ ∃ i : Fin 3, ¬ (p:ℤ)∣W i.castSucc := by
  exact primes_of_pencil pv hM hr (pencil_of_tangent hp hd hp0 h01 h02 h12 hprim hc hU hu3 hF hgh hA hA6 hres hclass) L

#print axioms auxiliary_direction
#print axioms reduced_primes
end ThreeCubesResearch.UniformPrimeProgressions
