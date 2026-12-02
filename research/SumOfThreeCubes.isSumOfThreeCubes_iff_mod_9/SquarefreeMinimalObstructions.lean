import SquarefreeCubicApplication

/-! Divisor-minimal failures at a fixed target, and reduction to the
largest-prime step on squarefree cube twists of that particular target. -/
namespace ThreeCubesResearch.SquarefreeCubicApplication
open SumOfThreeCubes

def Obstruction (n : ℤ) (L D : ℕ) : Prop :=
  1<D ∧ Squarefree D ∧ (∀ p : ℕ, p.Prime → p∣D → L<p ∧ ¬(p:ℤ)∣n) ∧
  IsSumOfThreeCubes ((D:ℤ)^3*n) ∧
  ∀ q : ℕ, q∣D → q<D → ¬IsSumOfThreeCubes ((q:ℤ)^3*n)

theorem minimal_obstruction (sieve : SieveInput) {n : ℤ} (adm : Admissible n)
    (failure : ¬IsSumOfThreeCubes n) (L : ℕ) : ∃ D : ℕ, Obstruction n L D := by
  classical
  let G (D : ℕ) : Prop := 0<D ∧ Squarefree D ∧
    (∀ p : ℕ, p.Prime → p∣D → L<p ∧ ¬(p:ℤ)∣n) ∧ IsSumOfThreeCubes ((D:ℤ)^3*n)
  have some : ∃ D, G D := by
    obtain ⟨D,q,pos,sq,good,eq,_⟩ := exists_reduced sieve n adm L
    exact ⟨D,pos,sq,good,q 0,q 1,q 2,by rw [mul_comm,←eq]⟩
  let D := Nat.find some
  obtain ⟨pos,sq,good,rep⟩ : G D := Nat.find_spec some
  have h1 : D≠1 := by rintro h; exact failure (by simpa [h] using rep)
  refine ⟨D,by omega,sq,good,rep,?_⟩
  intro q dv lt rq
  apply Nat.find_min some lt
  have q0 : 0<q := by
    by_contra! z
    have e := Nat.eq_zero_of_le_zero z
    simp [e] at dv
    omega
  exact ⟨q0,sq.squarefree_of_dvd dv,fun p hp hq => good p hp (hq.trans dv),rq⟩

/-- When n fails, there are infinitely many distinct minimal obstructions
whose prime supports are pairwise disjoint. -/
theorem disjoint_obstructions (sieve : SieveInput) {n : ℤ} (adm : Admissible n)
    (failure : ¬IsSumOfThreeCubes n) (L : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, Obstruction n L (f i)) ∧
      Pairwise (fun i j => (f i).Coprime (f j)) := by
  choose step prop using minimal_obstruction sieve adm failure
  have large (t : ℕ) : t<step t := by
    obtain ⟨d1,_,gd,_,_⟩ := prop t
    have hp := Nat.minFac_prime (show step t ≠ 1 by omega)
    have dv := Nat.minFac_dvd (step t)
    exact ((gd _ hp dv).1).trans_le (Nat.le_of_dvd (by omega) dv)
  let f : ℕ → ℕ := Nat.rec (step L) (fun _ d => step d)
  have fzero : f 0=step L := rfl
  have fsucc (i : ℕ) : f (i+1)=step (f i) := rfl
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun i => (fsucc i).symm ▸ large (f i))
  have hL (i : ℕ) : L≤f i := (large L).le.trans ((fzero ▸ inc.monotone (Nat.zero_le i)) : step L ≤ f i)
  have obs (i : ℕ) : Obstruction n L (f i) := by
    cases i with
    | zero => exact prop L
    | succ i =>
      obtain ⟨e,sq,gd,r,minimal⟩ := prop (f i)
      exact ⟨e,sq,fun p hp dv => ⟨(hL i).trans_lt (gd p hp dv).1,(gd p hp dv).2⟩,r,minimal⟩
  have dis (i j : ℕ) (lt : i<j) : (f i).Coprime (f j) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    apply Nat.coprime_of_dvd
    intro p hp di dj
    have low := (Nat.le_of_dvd (show 0<f i from lt_trans Nat.zero_lt_one (obs i).1) di).trans
      (inc.monotone (show i≤k by omega))
    have high := ((prop (f k)).2.2.1 p hp dj).1
    omega
  refine ⟨f,inc,obs,?_⟩
  intro i j ne
  rcases ne.lt_or_gt with h|h
  · exact dis i j h
  · exact (dis j i h).symm

/-- A candidate canceller is the largest remaining prime, and the lower
cube cofactor uses distinct primes strictly between max(B, |n|) and p. -/
def LargestStepAt (n : ℤ) (B : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → max B n.natAbs < p → Squarefree q →
    (∀ l : ℕ, l.Prime → l∣q → max B n.natAbs < l ∧ l<p) →
    IsSumOfThreeCubes ((p:ℤ)^3*((q:ℤ)^3*n)) → IsSumOfThreeCubes ((q:ℤ)^3*n)

theorem fixed_target_iff (sieve : SieveInput) {n : ℤ} (adm : Admissible n) :
    IsSumOfThreeCubes n ↔ ∃ B, LargestStepAt n B := by
  constructor
  · rintro ⟨x,y,z,eq⟩
    refine ⟨0,fun _ q _ _ _ _ _ => ⟨q*x,q*y,q*z,?_⟩⟩
    rw [eq]; ring
  · rintro ⟨B,cancel⟩
    by_contra failure
    obtain ⟨D,one,sq,good,rep,minimal⟩ := minimal_obstruction sieve adm failure (max B n.natAbs)
    have pos : D≠0 := by omega
    have nonempty : D.primeFactors.Nonempty :=
      ⟨D.minFac,(Nat.minFac_prime (show D≠1 by omega)).mem_primeFactors (Nat.minFac_dvd D) pos⟩
    let p := D.primeFactors.max' nonempty
    have pm := D.primeFactors.max'_mem nonempty
    have hp : p.Prime := (Nat.mem_primeFactors.mp pm).1
    obtain ⟨q,eq⟩ := (Nat.mem_primeFactors.mp pm).2.1
    change D=p*q at eq
    have qpos : 0<q := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,mul_zero] at eq
      exact pos eq
    have qdv : q∣D := eq ▸ dvd_mul_left q p
    have no : ¬p∣q := by
      intro h
      exact hp.not_isUnit (sq p (eq ▸ Nat.mul_dvd_mul_left p h))
    apply minimal q qdv (eq ▸ lt_mul_of_one_lt_left qpos hp.one_lt)
    apply cancel p q hp (good p hp (eq ▸ dvd_mul_right p q)).1 (sq.squarefree_of_dvd qdv)
    · intro l hl dv
      have ld := dv.trans qdv
      have le : l≤p := Finset.le_max' _ _ (hl.mem_primeFactors ld pos)
      exact ⟨(good l hl ld).1,lt_of_le_of_ne le (fun e => no (e ▸ dv))⟩
    · convert rep using 1
      rw [eq]; push_cast; ring

/-- The sole cancellation prime can be required to exceed all prime
divisors of the entire lower target m. -/
def LargestPrimeCancellation : Prop :=
  ∃ B : ℕ, ∀ (p : ℕ) (m : ℤ), p.Prime → B<p →
    (∀ l : ℕ, l.Prime → (l:ℤ)∣m → l<p) →
    IsSumOfThreeCubes ((p:ℤ)^3*m) → IsSumOfThreeCubes m

theorem largest_prime_iff (sieve : SieveInput) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ Admissible n) ↔ LargestPrimeCancellation := by
  constructor
  · intro global
    obtain ⟨B,cancel⟩ := (large_prime_iff sieve).mp global
    exact ⟨B,fun p m hp hB top => cancel p m hp hB (fun dv => (top p hp dv).false)⟩
  · rintro ⟨B,cancel⟩ n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun adm => ?_⟩
    by_cases nz : n=0
    · exact nz ▸ ⟨0,0,0,by norm_num⟩
    apply (fixed_target_iff sieve adm).mpr
    refine ⟨B,?_⟩
    intro p q hp hB _ rough rep
    apply cancel p _ hp ((le_max_left _ _).trans_lt hB) _ rep
    intro l hl hdiv
    have lZ : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    rcases lZ.dvd_mul.mp hdiv with hq|hn
    · exact (rough l hl (by exact_mod_cast lZ.dvd_of_dvd_pow hq)).2
    · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp hn)).trans_lt
        ((le_max_right _ _).trans_lt hB)

#print axioms minimal_obstruction
#print axioms disjoint_obstructions
#print axioms fixed_target_iff
#print axioms largest_prime_iff
end ThreeCubesResearch.SquarefreeCubicApplication
