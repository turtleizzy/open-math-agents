import Dec27CRWholeAllocation
import Dec27CRWhole

/-! Removing an arbitrary split divisor and prescribing a unit cofactor. -/

namespace ThreeCubesResearch.CRSplit.Whole

variable {m ℓ : ℤ}

/-- For a split multiplier d supported on primes where the cubic has a
root, and J supported at exactly those primes, the residual is d times a
cofactor A in any prescribed unit class modulo J. The cofactor has only
split divisors greater than M. -/
theorem Base.cofactor (f : Base m ℓ) {d J : ℕ} (hd : 0<d) (hJ : 0<J)
    (cover : d∣J) (supp : ∀ p : ℕ, p.Prime → p∣J → p∣d)
    (good : ∀ p : ℕ, p.Prime → p∣d → p%3=1 ∧ ¬(p:ℤ)∣ℓ ∧ ∃ a : ℤ, (p:ℤ)∣m^2*a^3-ℓ)
    {u : ℤ} (hu : IsCoprime (J:ℤ) u) (M : ℕ) (L : ℤ) :
    ∃ z A : ℤ, L<z ∧ z%3=1 ∧ (m^2*z^3-ℓ)%2=1 ∧ m^2*z^3-ℓ=d*A ∧ A ≡ u [ZMOD J] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣A → p>M ∧ p%3=1 := by
  let T (p : ℕ) := p∣d
  let N := max M (d*J)
  have localData (p : ℕ) : ∃ a j : ℤ, p.Prime → T p →
      p%3=1 ∧ ¬(p:ℤ)∣ℓ ∧ (p:ℤ)∣m^2*a^3-ℓ ∧ (p:ℤ)∣j^2+3 ∧ (p:ℤ)∣(d:ℤ)*u := by
    by_cases h : p.Prime ∧ T p
    · obtain ⟨hs,hn,a,ha⟩ := good p h.1 h.2
      obtain ⟨j,hj⟩ := split_sqrt_prime h.1 hs
      have pd : p∣d := h.2
      exact ⟨a,j,fun _ _ => ⟨hs,hn,ha,by simpa using hj.symm.dvd,
        dvd_mul_of_dvd_left (by exact_mod_cast pd) _⟩⟩
    exact ⟨0,0,fun hp ht => (h ⟨hp,ht⟩).elim⟩
  choose a j he using localData
  have pos := Nat.mul_pos hd hJ
  obtain ⟨K,B,C,D,t,z,c,hz,dir,sp⟩ := f.prescribed N T a j
    (fun _ => d*u) (fun p => (d*J).factorization p) (fun p hp _ => he p hp) L
  have eq : m^2*z^3-ℓ ≡ (d:ℤ)*u [ZMOD ((d*J:ℕ):ℤ)] := by
    apply assemble pos
    intro p hp pd
    have hl : p≤N := (Nat.le_of_dvd pos pd).trans (le_max_right _ _)
    have ht : T p := (hp.dvd_mul.mp pd).elim id (supp p hp)
    exact (dir p hp hl ht).value
  rw [Int.natCast_mul] at eq
  obtain ⟨v,hv⟩ := eq.symm.dvd
  let A := u+J*v
  have e : m^2*z^3-ℓ=(d:ℤ)*A := by unfold A;linear_combination hv
  refine ⟨z,A,hz,c.mod_z,c.parity,e,Int.ModEq.symm
    (Int.modEq_iff_dvd.mpr ⟨v,by unfold A;ring⟩),?_⟩
  intro p hp pa
  have ds := sp p hp (by rw [e];exact dvd_mul_of_dvd_right pa _)
  refine ⟨?_,ds.1⟩
  have nt : ¬T p := by
    intro pd
    have pj : (p:ℤ)∣J := by exact_mod_cast dvd_trans (show p∣d from pd) cover
    have pu : (p:ℤ)∣u := by
      have h := dvd_sub pa (dvd_mul_of_dvd_left pj v)
      simpa [A] using h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      ((hu.of_isCoprime_of_dvd_left pj).isUnit_of_dvd pu)
  exact lt_of_le_of_lt (le_max_left _ _) (ds.2.resolve_right nt)

theorem Scale.root (s : Scale ℓ m h) {p : ℕ} (hp : p.Prime) (hs : p%3=1)
    {a : ℤ} (ha : (p:ℤ)∣a^3-ℓ) :
    ∃ z : ℤ, (p:ℤ)∣m^2*z^3-ℓ := by
  have ch : IsCoprime (p:ℤ) h := by
    rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
    · exact ⟨0,1,by ring⟩
    · have cp : IsCoprime (p:ℤ) 3 :=
        cp_cast hp (by simpa using (prime_two_three hp (split_gt hp hs)).2)
      simpa using cp.pow_right (n:=2)
  obtain ⟨x,y,e⟩ := ch
  have eq : h*(y*a) ≡ a [ZMOD p] :=
    Int.modEq_iff_dvd.mpr ⟨x*a,by linear_combination -a*e⟩
  exact ⟨y*a,by rw [←s.factor]; exact ((eq.pow 3).sub_right ℓ).dvd_iff.mpr ha⟩

theorem Scale.cofactor (s : Scale ℓ m h) (ne : ℓ≠0) {d J : ℕ} (hd : 0<d) (hJ : 0<J)
    (cover : d∣J) (supp : ∀ p : ℕ, p.Prime → p∣J → p∣d)
    (good : ∀ p : ℕ, p.Prime → p∣d → p%3=1 ∧ ¬(p:ℤ)∣ℓ ∧ ∃ a : ℤ, (p:ℤ)∣a^3-ℓ)
    {u : ℤ} (hu : IsCoprime (J:ℤ) u) (M : ℕ) (L : ℤ) :
    ∃ x A : ℤ, L<x ∧ x%2=1-ℓ%2 ∧
      (Oriented ℓ → (x^3-ℓ)%9=1 ∨ (x^3-ℓ)%9=7) ∧
      x^3-ℓ=d*A ∧ A ≡ u [ZMOD J] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣A → p>M ∧ p%3=1 := by
  obtain ⟨z,A,hz,e,e₂,eq,hA,hp⟩ := (s.base ne).cofactor hd hJ cover supp (by
    intro p pp pd
    obtain ⟨hs,hn,a,ha⟩ := good p pp pd
    exact ⟨hs,hn,s.root pp hs ha⟩) hu M (max L 0)
  refine ⟨h*z,A,?_,parity (by rw [s.factor];exact e₂),fun o => s.nine o e,
    (s.factor z).trans eq,hA,hp⟩
  have hL : L<z := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr s.pos) (show 0≤z by omega)]

#print axioms Base.cofactor
#print axioms Scale.cofactor

end ThreeCubesResearch.CRSplit.Whole
