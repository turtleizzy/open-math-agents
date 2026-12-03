import Mathlib

/-! Exact prime denominators on positive points with a positive integral third preimage. -/
namespace ThreeCubesResearch.PositivePrimeThreeDivision

variable {R : Type*} [CommRing R]

def rawX (u v : R) : R := -u^9+3*u^6*v^3+6*u^3*v^6+v^9
def rawY (u v : R) : R := u^9+6*u^6*v^3+3*u^3*v^6-v^9
def rawD (u v : R) : R := 3*u*v*(u^6+u^3*v^3+v^6)

theorem triple_identity (u v : R) :
    (rawX u v)^3+(rawY u v)^3=(u^3+v^3)*(rawD u v)^3 := by
  unfold rawX rawY rawD
  ring

/-- The tangent's third point has coordinates (T1/E,T2/E). Swapping them gives 2P. -/
theorem tangent (u v : R) :
    let t₁ := u*(u^3+2*v^3)
    let t₂ := -v*(2*u^3+v^3)
    let e := u^3-v^3
    t₁^3+t₂^3=(u^3+v^3)*e^3 ∧ u^2*t₁+v^2*t₂=(u^3+v^3)*e := by
  dsimp
  constructor <;> ring

/-- Collinearity with P and 2P, so the displayed triple is -3P on the smooth Fermat curve. -/
theorem chord (u v : R) :
    let a := -v*(2*u^3+v^3)
    let b := u*(u^3+2*v^3)
    let e := u^3-v^3
    u*(b*rawD u v-e*rawY u v)-v*(a*rawD u v-e*rawX u v)
      +(a*rawY u v-b*rawX u v)=0 := by
  dsimp [rawD,rawX,rawY]
  ring

def U (q : R) := 4*q
def V (q : R) := 4*q+3
def h (q : R) := (U q)^2+3*U q+3
def A (q : R) := (U q)^9+18*(U q)^6*h q+81*(U q)^3*(h q)^2+81*(h q)^3
def B (q : R) := (U q)^9+9*(U q)^6*h q-81*(h q)^3
def g (q : R) := 4*V q*((U q)^6+9*(U q)^3*h q+27*(h q)^2)
def mass (q : R) := (g q)^3*((U q)^3+(V q)^3)

theorem normalize (q : R) :
    rawX (U q) (V q)=9*A q ∧ rawY (U q) (V q)=9*B q ∧
    rawD (U q) (V q)=9*q*g q := by
  dsimp [rawX,rawY,rawD,U,V,A,B,g,h]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem source_target (q z : ℚ) (hq : q ≠ 0) :
    (A q/q)^3+(B q/q)^3+z^3=mass q+z^3 ∧
    (g q*U q)^3+(g q*V q)^3+z^3=mass q+z^3 := by
  obtain ⟨ex,ey,ed⟩ := normalize q
  have e := triple_identity (U q) (V q)
  rw [ex,ey,ed] at e
  constructor
  · field_simp [hq]
    unfold mass
    linear_combination e/729
  · unfold mass
    ring

theorem positive (q : ℤ) (hq : 5 ≤ q) :
    0<A q ∧ 0<B q ∧ 0<g q ∧ 0<U q ∧ 0<V q := by
  obtain ⟨k,hk⟩ := Int.le.dest hq
  have e : q=5+(k:ℤ) := by omega
  rw [e]
  dsimp [A,B,g,h,U,V]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

theorem prime_residues {p : ℕ} [Fact p.Prime] (hp : 3<p) :
    A (p:ZMod p)≠0 ∧ B (p:ZMod p)≠0 ∧ g (p:ZMod p)≠0 := by
  have p2 : (2 : ZMod p)≠0 := fun e => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff 2 p).mp e)
  have p3 : (3 : ZMod p)≠0 := fun e => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff 3 p).mp e)
  simp only [ZMod.natCast_self, A,B,g,h,U,V,mul_zero,zero_pow (by decide : 9≠0),
    zero_pow (by decide : 6≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
    zero_mul,zero_add,add_zero]
  constructor
  · convert pow_ne_zero 7 p3 using 1
    ring
  constructor
  · convert neg_ne_zero.mpr (pow_ne_zero 7 p3) using 1
    ring
  · convert mul_ne_zero (pow_ne_zero 2 p2) (pow_ne_zero 6 p3) using 1
    ring

theorem hard_residue (q : ZMod 9) (hu : q^6=1) :
    mass q=2 ∧ (2:ZMod 9)^3*mass q= -2 := by
  revert hu q
  decide

/-- Each reduced fraction a/p with nonzero reduction is integral after exactly the multiples of p. -/
theorem clearing_iff {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : (a : ZMod p) ≠ 0) (i : ℤ) :
    (∃ b : ℤ, (i : ℚ) * ((a : ℚ) / p) = b) ↔ (p : ℤ) ∣ i := by
  have hp := Fact.out (p := p.Prime)
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  constructor
  · rintro ⟨b,hb⟩
    have hq : (i:ℚ)*(a:ℚ)=(b:ℚ)*(p:ℚ) := by
      field_simp at hb
      simpa [mul_comm] using hb
    have hz : i*a=b*(p:ℤ) := by exact_mod_cast hq
    have hpa : ¬ (p:ℤ) ∣ a := fun hd => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).2 hd)
    exact (pr.dvd_mul.1 (show (p:ℤ)∣i*a from hz ▸ dvd_mul_left _ _)).resolve_right hpa
  · rintro ⟨j,rfl⟩
    refine ⟨j*a,?_⟩
    push_cast
    field_simp

/-- The two positive companions keep exact denominator p also after any p-unit integral dilation. -/
theorem exact_denominators {p : ℕ} [Fact p.Prime] (hp : 3<p) (j i : ℤ) (hj : (j:ZMod p)≠0) :
    ((∃ b : ℤ, (i:ℚ)*(((j*A (p:ℤ):ℤ):ℚ)/p)=b) ↔ (p:ℤ)∣i) ∧
    ((∃ b : ℤ, (i:ℚ)*(((j*B (p:ℤ):ℤ):ℚ)/p)=b) ↔ (p:ℤ)∣i) := by
  obtain ⟨ha,hb,_⟩ := prime_residues hp
  constructor
  · apply clearing_iff
    simpa [A,U,h] using mul_ne_zero hj ha
  · apply clearing_iff
    simpa [B,U,h] using mul_ne_zero hj hb

#print axioms clearing_iff
#print axioms exact_denominators
#print axioms triple_identity
#print axioms tangent
#print axioms chord
#print axioms normalize
#print axioms source_target
#print axioms positive
#print axioms prime_residues
#print axioms hard_residue

end ThreeCubesResearch.PositivePrimeThreeDivision
