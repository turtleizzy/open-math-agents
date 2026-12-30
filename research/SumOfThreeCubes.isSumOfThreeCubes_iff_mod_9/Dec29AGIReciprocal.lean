import Mathlib

/-! Arithmetic reductions and algebraic identities for the reciprocal-total
exclusion. The descent on curves and elliptic Chabauty are paper proofs. -/

namespace ThreeCubesResearch.AGI.Reciprocal

set_option maxHeartbeats 1000000

section Parity

/-- An integer whose odd-prime valuations are even is a square or twice a
square up to sign. Its residue at three resolves the sign. -/
theorem squareClass (z : ℤ) (h3 : (z : ZMod 3) = -1)
    (h : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → 2 ∣ padicValInt p z) :
    ∃ y : ℤ, z = -(y^2) ∨ z = 2*y^2 := by
  have hz : z ≠ 0 := by
    intro h0
    rw [h0] at h3
    norm_num at h3
  let n := z.natAbs
  let W := n.primeFactors.erase 2
  let P := ∏ p ∈ W, p ^ (n.factorization p / 2)
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hw : ∏ p ∈ W, p ^ n.factorization p = P^2 := by
    unfold P
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hp2,hpp⟩ := Finset.mem_erase.mp hp
    have hpp' := (Nat.mem_primeFactors.mp hpp).1
    have hdiv : 2 ∣ n.factorization p := by
      rw [Nat.factorization_def n hpp']
      exact h p hpp' hp2
    rw [← pow_mul, Nat.div_mul_cancel hdiv]
  have hfold : (∏ p ∈ W, p ^ n.factorization p) * 2 ^ n.factorization 2 = n := by
    by_cases h2 : 2 ∈ n.primeFactors
    · exact (Finset.prod_erase_mul _ (fun p => p ^ n.factorization p) h2).trans
        (Nat.prod_primeFactors_pow_factorization hn).symm
    · have hnd : ¬2 ∣ n := fun hh => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hh,hn⟩)
      unfold W
      rw [Finset.erase_eq_of_notMem h2, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, mul_one]
      exact (Nat.prod_primeFactors_pow_factorization hn).symm
  let y := P * 2 ^ (n.factorization 2 / 2)
  have hyp : n = y^2 * 2^(n.factorization 2 % 2) := by
    calc
      n = P^2 * 2 ^ n.factorization 2 := by rw [hw] at hfold; exact hfold.symm
      _ = y^2 * 2 ^ (n.factorization 2 % 2) := by
        unfold y
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
        congr 2
        omega
  have hnsq : n = y^2 ∨ n = 2*y^2 := by
    rcases (show n.factorization 2 % 2 = 0 ∨ n.factorization 2 % 2 = 1 by omega) with h0|h1
    · left
      rw [h0,pow_zero,mul_one] at hyp
      exact hyp
    · right
      rw [h1,pow_one,mul_comm] at hyp
      exact hyp
  have hm : ∀ a : ZMod 3, a^2 ≠ -1 ∧ -(2*a^2) ≠ -1 := by decide
  refine ⟨y, ?_⟩
  rcases hnsq with hsq|htw
  · rcases Int.natAbs_eq_iff.mp hsq with hz'|hz'
    · rw [hz'] at h3
      push_cast at h3
      exact ((hm y).1 h3).elim
    · left
      simpa using hz'
  · rcases Int.natAbs_eq_iff.mp htw with hz'|hz'
    · right
      simpa using hz'
    · rw [hz'] at h3
      push_cast at h3
      exact ((hm y).2 h3).elim

def H {R : Type*} [CommRing R] (b c : R) := 16*b^3+24*b^2*c-9*c^3
def D {R : Type*} [CommRing R] (b c : R) :=
  32*b^6+96*b^5*c-360*b^3*c^3-540*b^2*c^4-324*b*c^5-81*c^6

theorem bezout {R : Type*} [CommRing R] (b c : R) :
    (512*b^5+960*b^4*c-1104*b^3*c^2-4536*b^2*c^3-3456*b*c^4-1161*c^5)*H b c +
    (-256*b^2-96*b*c+120*c^2)*D b c = 3^6*c^8 := by
  unfold H D
  ring

theorem Hcast {R : Type*} [CommRing R] (b c : ℤ) : ((H b c : ℤ) : R) = H (b:R) (c:R) := by
  unfold H
  push_cast
  rfl

theorem Dcast {R : Type*} [CommRing R] (b c : ℤ) : ((D b c : ℤ) : R) = D (b:R) (c:R) := by
  unfold D
  push_cast
  rfl

def Primitive (b c : ℤ) := ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ c → ¬(p : ℤ) ∣ b

theorem coprimeNumerator (b c : ℤ) (hbc : Primitive b c)
    (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hD : (p : ℤ) ∣ D b c) : ¬ (p : ℤ) ∣ c * H b c := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by norm_num; exact h0)
    have hh : p ∣ 2 := Int.natCast_dvd_natCast.mp hd
    exact ((Nat.dvd_prime Nat.prime_two).mp hh).elim hp.ne_one h2
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by norm_num; exact h0)
    have hh : p ∣ 3 := Int.natCast_dvd_natCast.mp hd
    exact ((Nat.dvd_prime Nat.prime_three).mp hh).elim hp.ne_one h3
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  rw [Dcast] at hd
  have hc : (c : ZMod p) ≠ 0 := by
    intro hc0
    have hb : (b : ZMod p) ≠ 0 :=
      fun hb0 => hbc p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc0)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb0)
    have hn : (2 : ZMod p)^5 * (b : ZMod p)^6 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hb)
    apply hn
    rw [hc0] at hd
    unfold D at hd
    linear_combination hd
  intro he
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  rw [Int.cast_mul,Hcast] at h
  have hh := (mul_eq_zero.mp h).resolve_left hc
  have hbez := bezout (b : ZMod p) (c : ZMod p)
  rw [hh,hd,mul_zero,mul_zero,zero_add] at hbez
  exact mul_ne_zero (pow_ne_zero _ hthree) (pow_ne_zero _ hc) hbez.symm

theorem atThree (b c : ℤ) (hbc : Primitive b c) :
    ∃ m u z : ℤ, (m = 1 ∨ m = 9) ∧ H b c = m*u ∧ D b c = m^2*z ∧
      (u : ZMod 3) ≠ 0 ∧ (z : ZMod 3) = -1 := by
  by_cases hb : 3 ∣ b
  · have hc : (c : ZMod 3) ≠ 0 := by
      intro hc0
      exact hbc 3 Nat.prime_three ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc0) hb
    obtain ⟨a,rfl⟩ := hb
    refine ⟨9,48*a^3+24*a^2*c-c^3,
      288*a^6+288*a^5*c-120*a^3*c^3-60*a^2*c^4-12*a*c^5-c^6,
      Or.inr rfl, ?_, ?_, ?_⟩
    · unfold H
      ring
    · unfold D
      ring
    · push_cast
      exact (show ∀ x y : ZMod 3, y ≠ 0 →
        48*x^3+24*x^2*y-y^3 ≠ 0 ∧
        288*x^6+288*x^5*y-120*x^3*y^3-60*x^2*y^4-12*x*y^5-y^6 = -1
        by decide) a c hc
  · have hb' : (b : ZMod 3) ≠ 0 :=
      fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    refine ⟨1,H b c,D b c,Or.inl rfl,by simp,by simp,?_⟩
    rw [Hcast,Dcast]
    exact (show ∀ x y : ZMod 3, x ≠ 0 → H x y ≠ 0 ∧ D x y = -1 by decide) b c hb'

def level (b c : ℤ) : ℚ :=
  3^3 * ((c * H b c : ℤ) : ℚ)^3 / (2^8 * ((D b c : ℤ) : ℚ)^2)

theorem valLevel (b c : ℤ) (hc : c ≠ 0) (hbc : Primitive b c)
    (p : ℕ) [Fact (Nat.Prime p)] :
    padicValRat p (level b c) =
      3*padicValRat p 3 + 3*(padicValInt p (c*H b c) : ℤ) -
      (8*padicValRat p 2 + 2*(padicValInt p (D b c) : ℤ)) := by
  obtain ⟨m,u,z,hm,hH,hD,hu,hz⟩ := atThree b c hbc
  have hm' : m ≠ 0 := by omega
  have hu' : u ≠ 0 := fun h0 => hu (by rw [h0]; simp)
  have hz' : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    norm_num at hz
  have hn : ((c * H b c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero hc (show H b c ≠ 0 by rw [hH]; exact mul_ne_zero hm' hu')
  have hd : ((D b c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (show D b c ≠ 0 by rw [hD]; exact mul_ne_zero (pow_ne_zero _ hm') hz')
  unfold level
  rw [padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
       (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)),
      padicValRat.mul (by norm_num) (pow_ne_zero _ hn),
      padicValRat.mul (by norm_num) (pow_ne_zero _ hd)]
  simp only [padicValRat.pow, padicValRat.of_int, Nat.cast_ofNat]

theorem valNatZero (p k : ℕ) (h : ¬ p ∣ k) : padicValRat p (k : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]
  simp

theorem valThreePositive (b c : ℤ) (hc : c ≠ 0) (hbc : Primitive b c) :
    0 < padicValRat 3 (level b c) := by
  obtain ⟨m,u,z,hm,hH,hD,hu,hz⟩ := atThree b c hbc
  have hm' : m ≠ 0 := by omega
  have hu' : u ≠ 0 := fun h0 => hu (by rw [h0]; simp)
  have hz' : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    norm_num at hz
  have hzu : padicValInt 3 z = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro hz0
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz0] at hz
    norm_num at hz
  have huu : padicValInt 3 u = 0 := padicValInt.eq_zero_of_not_dvd
    (fun hu0 => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu0))
  have hmu : padicValInt 3 m ≤ 2 := by
    rcases hm with rfl|rfl
    · rw [padicValInt.eq_zero_of_not_dvd (by norm_num)]
      decide
    · change padicValNat 3 (3^2) ≤ 2
      rw [padicValNat.prime_pow]
  have htwo : padicValRat 3 2 = 0 := by
    simpa using valNatZero 3 2 (by decide)
  have hthree : padicValRat 3 3 = 1 := by
    simpa using padicValRat.self (show 1 < 3 by decide)
  rw [valLevel b c hc hbc, htwo,hthree,hH,hD, sq,
      padicValInt.mul hc (mul_ne_zero hm' hu'),padicValInt.mul hm' hu',
      padicValInt.mul (mul_ne_zero hm' hm') hz',padicValInt.mul hm' hm',hzu,huu]
  omega

def UnramifiedTest (L : ℚ) :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 3 → padicValRat p L < 0 → 4 ∣ padicValRat p L

theorem parity (b c : ℤ) (hc : c ≠ 0) (hbc : Primitive b c)
    (hu : UnramifiedTest (level b c)) (p : ℕ) (hp : Nat.Prime p)
    (h2 : p ≠ 2) (h3 : p ≠ 3) : 2 ∣ padicValInt p (D b c) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hd : (p : ℤ) ∣ D b c
  · have hnum := padicValInt.eq_zero_of_not_dvd (coprimeNumerator b c hbc p hp h2 h3 hd)
    have htwo : padicValRat p 2 = 0 := by
      simpa using valNatZero p 2 (fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one h2)
    have hthree : padicValRat p 3 = 0 := by
      simpa using valNatZero p 3 (fun h => ((Nat.dvd_prime Nat.prime_three).mp h).elim hp.ne_one h3)
    have heq := valLevel b c hc hbc p
    rw [hnum,htwo,hthree] at heq
    by_cases hneg : padicValRat p (level b c) < 0
    · have := hu p hp h3 hneg
      omega
    · omega
  · rw [padicValInt.eq_zero_of_not_dvd hd]
    simp

theorem classOfUnramified (b c : ℤ) (hc : c ≠ 0) (hbc : Primitive b c)
    (hu : UnramifiedTest (level b c)) :
    ∃ y : ℤ, D b c = -(y^2) ∨ D b c = 2*y^2 := by
  obtain ⟨m,u,z,hm,_,hD,_,hz⟩ := atThree b c hbc
  have hm' : m ≠ 0 := by omega
  have hz' : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    norm_num at hz
  have hval (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) : 2 ∣ padicValInt p z := by
    by_cases h3 : p = 3
    · subst p
      have hn : ¬(3 : ℤ) ∣ z := by
        intro hd
        have h0 : (z : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        rw [h0] at hz
        norm_num at hz
      rw [padicValInt.eq_zero_of_not_dvd hn]
      simp
    · have : Fact (Nat.Prime p) := ⟨hp⟩
      have h := parity b c hc hbc hu p hp h2 h3
      rw [hD,sq,padicValInt.mul (mul_ne_zero hm' hm') hz',padicValInt.mul hm' hm'] at h
      omega
  obtain ⟨y,hy⟩ := squareClass z hz hval
  refine ⟨m*y,?_⟩
  rw [hD]
  rcases hy with rfl|rfl
  · left
    ring
  · right
    ring

end Parity

#print axioms valThreePositive
#print axioms classOfUnramified

section Root

/-- Real and omega coefficients of U (U+C)^3 for U = A+B*omega with
omega^2+omega+1=0. -/
def re {R : Type*} [CommRing R] (A B C : R) :=
  (A^2-B^2)^2-(2*A*B-B^2)^2+3*C*(A^3+B^3-3*A*B^2)+3*C^2*(A^2-B^2)+C^3*A
def im {R : Type*} [CommRing R] (A B C : R) :=
  2*(A^2-B^2)*(2*A*B-B^2)-(2*A*B-B^2)^2+
    3*C*(3*A^2*B-3*A*B^2)+3*C^2*(2*A*B-B^2)+C^3*B

theorem expandRoot {R : Type*} [CommRing R] (A B C w : R) (hw : w^2+w+1=0) :
    (A+B*w)*(A+B*w+C)^3 = re A B C + im A B C*w := by
  unfold re im
  grind

theorem reducedQuadratic {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (a b : K) (h0 : a^2-b^2=0) (h1 : 2*a*b-b^2=0) : a=0 ∧ b=0 := by
  have h : (2*a-b)*b=0 := by linear_combination h1
  rcases mul_eq_zero.mp h with hb|hb
  · have h' : 3*a^2=0 := by linear_combination -h0 + (2*a+b)*hb
    have ha := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h').resolve_left h3)
    exact ⟨ha,by simpa [ha] using hb⟩
  · exact ⟨eq_zero_of_pow_eq_zero (show a^2=0 by simpa [hb] using h0),hb⟩

structure RootData (L : ℚ) where
  A : ℤ
  B : ℤ
  C : ℤ
  j : ℤ
  hJ : j = 1 ∨ j = 9
  hC : C ≠ 0
  primitive : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ C → ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)
  vanishing : im A B C = 0
  value : L = ((re A B C : ℤ) : ℚ) / ((j : ℚ)* (C : ℚ)^4)

theorem numeratorUnit {L : ℚ} (R : RootData L) (p : ℕ) (hp : Nat.Prime p)
    (h3 : p ≠ 3) (hc : (p : ℤ) ∣ R.C) : ¬ (p : ℤ) ∣ re R.A R.B R.C := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by norm_num; exact h0)
    have hh : p ∣ 3 := Int.natCast_dvd_natCast.mp hd
    exact ((Nat.dvd_prime Nat.prime_three).mp hh).elim hp.ne_one h3
  intro h
  have hw := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hi := congrArg (fun x : ℤ => (x : ZMod p)) R.vanishing
  unfold re at hr
  unfold im at hi
  push_cast at hr hi
  simp only [hw, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),add_zero] at hr hi
  obtain ⟨ha,hb⟩ := reducedQuadratic hthree _ _ hr hi
  obtain ⟨ha',hb'⟩ := reducedQuadratic hthree _ _ ha hb
  exact R.primitive p hp hc ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha',
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb'⟩

theorem unramified {L : ℚ} (R : RootData L) : UnramifiedTest L := by
  intro p hp h3 hneg
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hj : R.j ≠ 0 := by have := R.hJ; omega
  have hju : padicValInt p R.j = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    rcases R.hJ with h|h
    · rw [h]
      intro hd
      have hh : p ∣ 1 := Int.natCast_dvd_natCast.mp hd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hh)
    · rw [h]
      intro hd
      have hh : p ∣ 3^2 := Int.natCast_dvd_natCast.mp hd
      exact ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hh)).elim hp.ne_one h3
  have hn : ((re R.A R.B R.C : ℤ) : ℚ) ≠ 0 := by
    intro he
    rw [R.value,he,zero_div] at hneg
    simp at hneg
  have hj' : (R.j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hc' : (R.C : ℚ) ≠ 0 := by exact_mod_cast R.hC
  rw [R.value,padicValRat.div hn (mul_ne_zero hj' (pow_ne_zero _ hc')),
      padicValRat.mul hj' (pow_ne_zero _ hc'),padicValRat.pow,
      padicValRat.of_int,padicValRat.of_int,padicValRat.of_int,hju,Nat.cast_zero,Nat.cast_ofNat] at hneg ⊢
  by_cases hc : (p : ℤ) ∣ R.C
  · rw [padicValInt.eq_zero_of_not_dvd (numeratorUnit R p hp h3 hc)]
    omega
  · rw [padicValInt.eq_zero_of_not_dvd hc] at hneg
    omega

theorem ofRootData (b c : ℤ) (hc : c ≠ 0) (hbc : Primitive b c)
    (R : RootData (level b c)) :
    ∃ y : ℤ, D b c = -(y^2) ∨ D b c = 2*y^2 :=
  classOfUnramified b c hc hbc (unramified R)

theorem noThirdRow (R : RootData (-3/64)) : False := by
  have hv : padicValRat 2 (-3/64) = -6 := by
    have h3 : padicValRat 2 3 = 0 := by simpa using valNatZero 2 3 (by decide)
    have h2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (show 1 < 2 by decide)
    rw [show (64:ℚ) = 2^6 by norm_num, padicValRat.div (by norm_num) (by norm_num),
        padicValRat.neg, padicValRat.pow, h3,h2]
    norm_num
  have h := unramified R 2 Nat.prime_two (by decide) (by omega)
  omega

end Root

#print axioms expandRoot
#print axioms ofRootData
#print axioms noThirdRow

section Reduction

def genusTwo (a : ℚ) := ∃ y : ℚ, D a 1 = -(y^2) ∨ D a 1 = 2*y^2

def lambda (a : ℚ) := 27 * (H a 1)^3 / (256 * (D a 1)^2)

theorem homogeneous (b c : ℤ) (hc : c ≠ 0) :
    ((D b c : ℤ) : ℚ) = c^6*D ((b:ℚ)/c) 1 ∧
    ((H b c : ℤ) : ℚ) = c^3*H ((b:ℚ)/c) 1 := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  rw [Hcast,Dcast]
  unfold H D
  constructor <;> field_simp

theorem levelEq (b c : ℤ) (hc : c ≠ 0) : level b c = lambda ((b:ℚ)/c) := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  unfold level lambda
  rw [Int.cast_mul,(homogeneous b c hc).1,(homogeneous b c hc).2]
  rw [show (3:ℚ)^3*((c:ℚ)*(c^3*H ((b:ℚ)/c) 1))^3 =
      (c:ℚ)^12*(27*(H ((b:ℚ)/c) 1)^3) by ring,
      show (2:ℚ)^8*((c:ℚ)^6*D ((b:ℚ)/c) 1)^2 =
      (c:ℚ)^12*(256*(D ((b:ℚ)/c) 1)^2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hc')]

theorem genusTwoOfRoot (b c : ℤ) (hc : c ≠ 0) (hbc : Primitive b c)
    (R : RootData (level b c)) : genusTwo ((b:ℚ)/c) := by
  obtain ⟨y,hy⟩ := ofRootData b c hc hbc R
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hd := (homogeneous b c hc).1
  refine ⟨(y:ℚ)/c^3,?_⟩
  rcases hy with hy|hy
  · rw [hy] at hd
    push_cast at hd
    left
    field_simp
    linear_combination -hd
  · rw [hy] at hd
    push_cast at hd
    right
    field_simp
    linear_combination -hd

/-- The rational-point assertion needed to finish the smooth part is
stated explicitly as an input. Its proof is in the accompanying note. -/
theorem smoothReduction
    (points : ∀ a : ℚ, genusTwo a → a = 0 ∨ a = -1 ∨ a = -3/2)
    (b c : ℤ) (hc : c ≠ 0) (hbc : Primitive b c) (R : RootData (level b c)) :
    level b c = -3/256 ∨ level b c = -27/256 := by
  have ht := points _ (genusTwoOfRoot b c hc hbc R)
  have hL := levelEq b c hc
  rcases ht with ht|ht|ht
  · left
    rw [hL,ht]
    norm_num [lambda,H,D]
  · right
    rw [hL,ht]
    norm_num [lambda,H,D]
  · have he : level b c = -3/64 := by
      rw [hL,ht]
      norm_num [lambda,H,D]
    exact (noThirdRow (he ▸ R)).elim
end Reduction

#print axioms smoothReduction

section Algebra

variable {K : Type*} [Field K]

def F (v : K) := (v^3+6*v+2)^2-27*(v^2+v+1)^2
def f (r v : K) := v^2-(2*r+r^2)*v-1-r-2*r^2
def G (r v : K) :=
  v^4+(2*r+r^2)*v^3+(-6+3*r+6*r^2)*v^2+(-10+6*r+3*r^2)*v-3+7*r-r^2

theorem changeVariable (a : K) : F (2*a+1) = 2*D a 1 := by
  unfold F D
  ring

theorem factor (r v : K) (hr : r^3 = 2) : F v = f r v * G r v := by
  unfold F f G
  grind

theorem norm (v : K) : F v =
    (v^2-1)^3+2*(-2*v-1)^3+4*(-v-2)^3-6*(v^2-1)*(-2*v-1)*(-v-2) := by
  unfold F
  ring

def cubic (a b c d q X : K) :=
  X^3+c*X^2+(b*d-4*a*q^2)*X+b^2*q^2+a*d^2-4*a*c*q^2

theorem quarticMap (a b c d q X Y x y : K)
    (hx : x ≠ 0) (hq : 2*q ≠ 0)
    (h : y^2 = a*x^4+b*x^3+c*x^2+d*x+q^2)
    (hX : X*x^2 = 2*q*(y+q)+d*x)
    (hY : 2*q*Y = (X^2-4*a*q^2)*x-d*X-2*b*q^2) :
    Y^2 = cubic a b c d q X := by
  have hJ : (X^2-4*a*q^2)*x^2-2*(d*X+2*b*q^2)*x+d^2-4*q^2*(X+c)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination (X*x^2-d*x-2*q^2+2*q*y)*hX + 4*q^2*h
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  unfold cubic
  linear_combination (2*q*Y+(X^2-4*a*q^2)*x-d*X-2*b*q^2)*hY+(X^2-4*a*q^2)*hJ

theorem modelA (r X : K) (hr : r^3 = 2) :
    let t := X-(2-r-2*r^2)
    r^4*cubic (-3+7*r-r^2) (-10+6*r+3*r^2) (-6+3*r+6*r^2) (2*r+r^2) 1 X =
    r^4*t^3-(6*(r-1))^2*(1+r)^4*t := by
  unfold cubic
  dsimp
  grind

theorem modelB (r X : K) (hr : r^3 = 2) :
    let t := X-(-3*r-3*r^2)
    r^4*cubic (1+r+r^2) (-2-4*r-5*r^2) (9*r+9*r^2) (-18*r-9*r^2) (3*(1+r)) X =
    r^4*t^3-6^2*(1+r)^4*t := by
  unfold cubic
  dsimp
  grind

theorem quarticB (r x : K) (hr : r^3 = 2) :
    G r (x-2) = (r-1)*((1+r+r^2)*x^4+(-2-4*r-5*r^2)*x^3+
      (9*r+9*r^2)*x^2+(-18*r-9*r^2)*x+(3*(1+r))^2) := by
  unfold G
  grind

theorem quarticA (r x v : K) (hv : x*v=1) :
    x^4*G r v = (-3+7*r-r^2)*x^4+(-10+6*r+3*r^2)*x^3+
      (-6+3*r+6*r^2)*x^2+(2*r+r^2)*x+1 := by
  unfold G
  grind

end Algebra

#print axioms changeVariable
#print axioms factor
#print axioms norm
#print axioms quarticMap
#print axioms modelA
#print axioms modelB
#print axioms quarticA
#print axioms quarticB

section Collisions

def A (w : ℚ) := -6*w^3+12*w^2-6*w+1
def Ba (w : ℚ) := (3*w^3-15*w^2+21*w-5)/2
def Ca (w : ℚ) := 9*(w^2-2*w+2)/8
def Bb (w : ℚ) := (3*w^3+3*w^2-3*w+1)/2
def Cb (w : ℚ) := -3*w*(3*w-2)/8
def nodal (t a : ℚ) := t*(2*a^3+(1+t-2*a)^3)

theorem collision27 (w d : ℚ) :
    nodal (d-1/4) (3/4+w*d) + 27/256 = d^2 * (A w*d^2+Ba w*d+Ca w) ∧
    4*((Ba w)^2-4*A w*Ca w) =
    -11+42*w-75*w^2+96*w^3-81*w^4+18*w^5+9*w^6 := by
  unfold nodal A Ba Ca
  constructor <;> ring

theorem collision3 (w d : ℚ) :
    nodal (d-1/4) (1/4+w*d) + 3/256 = d^2 * (A w*d^2+Bb w*d+Cb w) ∧
    4*((Bb w)^2-4*A w*Cb w) =
    1-18*w+105*w^2-264*w^3+279*w^4-90*w^5+9*w^6 := by
  unfold nodal A Bb Cb
  constructor <;> ring

end Collisions

#print axioms collision27
#print axioms collision3

end ThreeCubesResearch.AGI.Reciprocal
