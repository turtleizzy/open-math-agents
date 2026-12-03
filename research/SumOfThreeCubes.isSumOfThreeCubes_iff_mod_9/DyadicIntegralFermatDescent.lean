import RamifiedCubeShiftOddClass

/-! Algebraic and combinatorial steps of the dyadic denominator-removal test.
The elliptic curve local theory and the primitive-divisor theorem are external. -/
namespace ThreeCubesResearch.DyadicIntegralFermatDescent

/-- Injectivity of localization modulo 2, together with absence of local
2-torsion, detects divisibility by every power of 2. -/
theorem local_powers {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (divide : ∀ P : A, ∀ R : B, f P=2 • R → ∃ Q : A, P=2 • Q)
    (inject : Function.Injective (fun R : B => 2 • R)) (e : ℕ) (P : A) (R : B)
    (h : f P=(2^e : ℕ) • R) : ∃ Q : A, P=(2^e : ℕ) • Q := by
  induction e generalizing P with
  | zero => exact ⟨P,by simp⟩
  | succ e ih =>
    have hd : f P=2 • ((2^e : ℕ) • R) := by simpa [pow_succ',mul_smul] using h
    obtain ⟨Q,hQ⟩ := divide P _ hd
    have hq : f Q=(2^e : ℕ) • R := inject (by simpa [hQ] using hd)
    obtain ⟨Q',hQ'⟩ := ih Q hq
    exact ⟨Q',by simp [hQ,hQ',pow_succ',mul_smul]⟩

/-- Each doubling introduces a genuinely new prime. The right endpoint then
has at least e prime factors in addition to all primes in the initial term. -/
theorem support_growth (W : ℕ → ℕ) (positive : ∀ i, 0<W i)
    (divides : ∀ i, W i ∣ W (i+1))
    (fresh : ∀ i, ∃ p : ℕ, p.Prime ∧ p∣W (i+1) ∧ ¬p∣W i) (e : ℕ) :
    (W 0).primeFactors.card + e ≤ (W e).primeFactors.card := by
  induction e with
  | zero => simp
  | succ i ih =>
    have sub := Nat.primeFactors_mono (divides i) (positive (i+1)).ne'
    obtain ⟨p,hp,hnew,hold⟩ := fresh i
    have pn := Nat.mem_primeFactors.mpr ⟨hp,hnew,(positive (i+1)).ne'⟩
    have po : p ∉ (W i).primeFactors := fun h => hold (Nat.mem_primeFactors.mp h).2.1
    have lt : (W i).primeFactors.card < (W (i+1)).primeFactors.card :=
      Finset.card_lt_card (lt_of_le_of_ne sub (by intro h; exact po (h ▸ pn)))
    omega

theorem integral_preimage (W : ℕ → ℕ) (positive : ∀ i, 0<W i)
    (divides : ∀ i, W i ∣ W (i+1))
    (fresh : ∀ i, ∃ p : ℕ, p.Prime ∧ p∣W (i+1) ∧ ¬p∣W i) (e : ℕ)
    (enough : (W e).primeFactors.card≤e) : W 0=1 := by
  have h := support_growth W positive divides fresh e
  by_contra bad
  obtain ⟨p,hp,hp0⟩ := Nat.exists_prime_and_dvd bad
  have he := Finset.card_pos.mpr (show (W 0).primeFactors.Nonempty from
    ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp0,(positive 0).ne'⟩⟩)
  omega

/-- Addition by the two rational 3-torsion choices is unnecessary to
compute their affine congruence coordinates. -/
theorem torsion_residues {a b M : ℚ} (h : a^3+b^3=M) :
    -a^3+M=b^3 ∧ (-a*b)^2=(-a)^2*b^2 := by
  constructor
  · linarith
  · ring

theorem marked_fourth :
    (-1256/183:ℚ)^3+(1265/183:ℚ)^3=7 ∧
    (183:ℕ).primeFactors.card=2 ∧ (8:ℤ)∣-1256 ∧
    (2:ℤ)^3+(-1)^3=7 := by decide +kernel

theorem H1_19_mark :
    (129:ℤ)^3+(-124)^3+133^3=19^3*(27*14) ∧
    133=19*(7:ℤ) ∧ (4:ℤ)∣-124 ∧
    (3:ℤ)^3+2^3+7^3=27*14 := by decide

theorem H2_three_mark :
    (4:ℤ)^3+5^3+15^3=27*132 ∧ (2:ℤ)^3+(-1)^3+5^3=132 := by decide

end ThreeCubesResearch.DyadicIntegralFermatDescent
#print axioms ThreeCubesResearch.DyadicIntegralFermatDescent.local_powers
#print axioms ThreeCubesResearch.DyadicIntegralFermatDescent.support_growth
#print axioms ThreeCubesResearch.DyadicIntegralFermatDescent.integral_preimage
#print axioms ThreeCubesResearch.DyadicIntegralFermatDescent.torsion_residues
#print axioms ThreeCubesResearch.DyadicIntegralFermatDescent.marked_fourth
#print axioms ThreeCubesResearch.DyadicIntegralFermatDescent.H1_19_mark
#print axioms ThreeCubesResearch.DyadicIntegralFermatDescent.H2_three_mark
