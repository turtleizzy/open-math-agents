import CubicValueCRT
import BinaryCubicSurjectivity

/-! For every admissible target there is a finite set of exceptional
primes. Outside that set every unit progression admits prime twists
represented by three cubes, given the translated cubic prime-values theorem. -/
namespace ThreeCubesResearch.GoodPrimeProgressions

open CubicPath CubicValueCRT PrimeDenominatorForms SumOfThreeCubes

def disc (f : Point ℤ) := BinaryCubicValues.discriminant (f 0) (f 1) (f 2) (f 3)

theorem represents_field {f : Point ℤ} {p : ℕ} [Fact p.Prime] {r : ℤ}
    (e : ∃ x y : ZMod p, BinaryCubicValues.form (f 0 : ZMod p) (f 1) (f 2) (f 3) x y=r) :
    Represents f r p := by
  obtain ⟨x,y,h⟩ := e
  refine ⟨x.val,y.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  simp only [value,form,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    ZMod.natCast_zmod_val,sub_eq_zero]
  exact h.symm

theorem nonsingular {f : Point ℤ} {p : ℕ} (hp : p.Prime) (hlarge : 11≤p)
    (hdisc : ¬ (p:ℤ)∣disc f) {r : ℤ} (hu : ¬(p:ℤ)∣r) : Represents f r p := by
  let : Fact p.Prime := ⟨hp⟩
  apply represents_field
  apply BinaryCubicValues.nonsingular_surjective hlarge
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (disc f) p).not.mpr hdisc
    simpa [disc,BinaryCubicValues.discriminant] using h
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd r p).not.mpr hu

private theorem no_root {f : Point ℤ} (ha : f 0≠0)
    (hi : Irreducible (polynomial (f 0) (f 1) (f 2) (f 3))) {x y : ℤ} (hy : y≠0) :
    value f x y ≠ 0 := by
  intro hz
  have ha' : (f 0:ℚ)≠0 := by exact_mod_cast ha
  have hd : (polynomial (f 0) (f 1) (f 2) (f 3)).natDegree=3 := by
    unfold polynomial; compute_degree!
  have hy' : (y:ℚ)≠0 := by exact_mod_cast hy
  apply hi.not_isRoot_of_natDegree_ne_one (by omega) (x:=(x:ℚ)/y)
  simp [Polynomial.IsRoot,polynomial]
  field_simp
  unfold value form at hz
  have hq : (f 0:ℚ)*(x:ℚ)^3+(f 1:ℚ)*x^2*y+(f 2:ℚ)*x*y^2+(f 3:ℚ)*y^3=0 := by exact_mod_cast hz
  linear_combination hq

theorem discriminant_ne_zero {f : Point ℤ} (ha : f 0≠0)
    (hi : Irreducible (polynomial (f 0) (f 1) (f 2) (f 3))) : disc f≠0 := by
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let q := b^2-3*a*c
  let j := 9*a*d-b*c
  let k := 2*b^3-9*a*b*c+27*a^2*d
  intro h
  by_cases hq : q=0
  · have hk : k^2=0 := by
      have eq : k^2=4*q^3-27*a^2*disc f := by
        dsimp [k,q,disc,BinaryCubicValues.discriminant,a,b,c,d]; ring
      rw [eq,hq,h]; ring
    have hk' : k=0 := by simpa using hk
    apply no_root ha hi (x:= -b) (y:=3*a) (mul_ne_zero (by decide) ha)
    calc
      value f (-b) (3*a)=a*k := by dsimp [value,form,a,b,c,d,k]; ring
      _=0 := by rw [hk',mul_zero]
  · apply no_root ha hi (x:=j) (y:=2*q) (mul_ne_zero (by decide) hq)
    calc
      value f j (2*q) = -k*disc f := by
        dsimp [value,form,k,q,j,disc,BinaryCubicValues.discriminant,a,b,c,d]; ring
      _=0 := by rw [h,mul_zero]

/-- The excluded modulus depends only on n, including when the modulus and
residue are chosen after the exclusion has been fixed. -/
theorem away_from_finite (pv : PrimeDenominatorClasses.TranslatedPrimeValues) {n : ℤ}
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ E : ℕ, E≠0 ∧ ∀ M : ℕ, M≠0 → M.Coprime E → ∀ r : ℤ, IsCoprime (M:ℤ) r →
      ∀ L : ℕ, ∃ p : ℕ, p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧ IsSumOfThreeCubes ((p:ℤ)^3*n) := by
  by_cases h : IsSumOfThreeCubes n
  · refine ⟨1,one_ne_zero,?_⟩
    intro M hm _ r hr L
    let : NeZero M := ⟨hm⟩
    obtain ⟨p,hl,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      ((ZMod.coe_int_isUnit_iff_isCoprime r M).2 hr) L
    obtain ⟨x,y,z,e⟩ := h
    exact ⟨p,hp,hl,he,p*x,p*y,p*z,by rw [e]; ring⟩
  obtain ⟨a,b,c,d,ha,hcop,hi,hrp⟩ := of_admissible hn h
  let f : Point ℤ := ![a,b,c,d]
  have cf : FixedPrimeForm.Certified n f := ⟨ha,hcop,hi,hrp⟩
  have nz := discriminant_ne_zero (f:=f) ha hi
  refine ⟨21*(disc f).natAbs,mul_ne_zero (by decide) (Int.natAbs_ne_zero.2 nz),?_⟩
  intro M hm hM r hr L
  apply in_progression pv cf hm hr _ L
  intro p hp hd
  have hfree : ¬p∣21*(disc f).natAbs := (hp.coprime_iff_not_dvd.1
    (Nat.Coprime.coprime_dvd_left hd hM))
  have h3 : p≠3 := by rintro rfl; exact hfree (dvd_mul_of_dvd_left (by decide) _)
  have h7 : p≠7 := by rintro rfl; exact hfree (dvd_mul_of_dvd_left (by decide) _)
  have hc : IsCoprime (p:ℤ) r := by
    obtain ⟨u,hu⟩ := hd
    rw [hu,Nat.cast_mul] at hr
    exact hr.of_mul_left_left
  rw [if_neg h3]
  by_cases hsmall : p<11
  · apply inert (f:=f) hcop hp _ hc
    interval_cases p <;> first | contradiction | decide
  apply nonsingular hp (by omega)
  · intro hb
    exact hfree (dvd_mul_of_dvd_right (by simpa using Int.natAbs_dvd_natAbs.2 hb) _)
  · exact (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).coprime_iff_not_dvd.1 hc

end ThreeCubesResearch.GoodPrimeProgressions
