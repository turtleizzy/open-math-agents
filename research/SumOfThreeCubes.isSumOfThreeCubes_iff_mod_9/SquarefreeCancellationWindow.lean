import SquarefreeMinimalObstructions

/-! A bounded number of distinct prime divisors of the rough squarefree
denominator is enough to restrict largest-prime cancellation to a polynomial
height interval for the lower target. -/
namespace ThreeCubesResearch.SquarefreeCubicApplication
open SumOfThreeCubes

def BoundedCensus (K : ℕ) : Prop :=
  ∀ n : ℤ, Admissible n → ∀ L : ℕ, ∃ D : ℕ, 0<D ∧ Squarefree D ∧
    (∀ p : ℕ, p.Prime → p∣D → L<p) ∧ D.primeFactors.card≤K ∧
    IsSumOfThreeCubes ((D:ℤ)^3*n)

def CancellationWindow (e : ℕ) : Prop :=
  ∃ B : ℕ, ∀ (p : ℕ) (m : ℤ), p.Prime → B<p → m.natAbs<p^e →
    (∀ l : ℕ, l.Prime → (l:ℤ)∣m → l<p) →
    IsSumOfThreeCubes ((p:ℤ)^3*m) → IsSumOfThreeCubes m

theorem cofactor_height {q p K : ℕ} {n : ℤ} (hp : p.Prime) (hn : n.natAbs<p)
    (sq : Squarefree q) (card : q.primeFactors.card≤K)
    (top : ∀ l : ℕ, l.Prime → l∣q → l<p) :
    ((q:ℤ)^3*n).natAbs<p^(3*K+1) := by
  have small : q≤p^K := calc
    q = ∏ l ∈ q.primeFactors, l := (Nat.prod_primeFactors_of_squarefree sq).symm
    _ ≤ p ^ q.primeFactors.card := Finset.prod_le_pow_card _ _ _ (by
      intro l h
      obtain ⟨hl,hq,_⟩ := Nat.mem_primeFactors.mp h
      exact (top l hl hq).le)
    _ ≤ p^K := Nat.pow_le_pow_right hp.pos card
  rw [Int.natAbs_mul, Int.natAbs_pow]
  change q^3*n.natAbs<p^(3*K+1)
  calc
    q^3 * n.natAbs ≤ (p^K)^3*n.natAbs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)
    _ < (p^K)^3 * p := Nat.mul_lt_mul_of_pos_left hn (pow_pos (pow_pos hp.pos _) _)
    _ = p^(3*K+1) := by rw [←pow_mul, Nat.mul_comm K 3, pow_succ]

theorem of_bounded_census {K : ℕ} (census : BoundedCensus (K+1))
    (cancel : CancellationWindow (3*K+1)) :
    ∀ n : ℤ, IsSumOfThreeCubes n ↔ Admissible n := by
  obtain ⟨B,cancel⟩ := cancel
  intro n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun adm => ?_⟩
  by_cases nz : n=0
  · exact nz ▸ ⟨0,0,0,by norm_num⟩
  obtain ⟨D,pos,sq,good,card,rep⟩ := census n adm (max B n.natAbs)
  let G (q : ℕ) : Prop := q∣D ∧ IsSumOfThreeCubes ((q:ℤ)^3*n)
  have some : ∃q, G q := ⟨D,dvd_refl _,rep⟩
  classical
  let d := Nat.find some
  obtain ⟨dv,r⟩ : G d := Nat.find_spec some
  by_cases one : d=1
  · simpa [one] using r
  have d0 : d≠0 := fun z => (Nat.ne_of_gt pos) (by simpa [z] using dv)
  have nonempty : d.primeFactors.Nonempty :=
    ⟨d.minFac,(Nat.minFac_prime one).mem_primeFactors (Nat.minFac_dvd d) d0⟩
  let p := d.primeFactors.max' nonempty
  have pm := d.primeFactors.max'_mem nonempty
  have hp : p.Prime := (Nat.mem_primeFactors.mp pm).1
  obtain ⟨q,eq⟩ := (Nat.mem_primeFactors.mp pm).2.1
  change d=p*q at eq
  have qpos : 0<q := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at eq
    exact d0 eq
  have qdv : q∣d := eq ▸ dvd_mul_left q p
  have pdv : p∣d := eq ▸ dvd_mul_right p q
  have big := good p hp (pdv.trans dv)
  have sqd := sq.squarefree_of_dvd dv
  have sqq := sqd.squarefree_of_dvd qdv
  have no : ¬p∣q := fun h => hp.not_isUnit (sqd p (eq ▸ Nat.mul_dvd_mul_left p h))
  have top (l : ℕ) (hl : l.Prime) (hq : l∣q) : l<p := by
    have le : l≤p := Finset.le_max' _ _ (hl.mem_primeFactors (hq.trans qdv) d0)
    exact lt_of_le_of_ne le (fun e => no (e ▸ hq))
  have cd : d.primeFactors.card≤K+1 :=
    (Finset.card_le_card (Nat.primeFactors_mono dv (Nat.ne_of_gt pos))).trans card
  have cq : q.primeFactors.card≤K := by
    have outside : p∉q.primeFactors := fun h => no (Nat.mem_primeFactors.mp h).2.1
    rw [eq, Nat.primeFactors_mul hp.ne_zero (Nat.ne_of_gt qpos),hp.primeFactors,
        Finset.singleton_union,Finset.card_insert_of_notMem outside] at cd
    omega
  have hn := (le_max_right _ _).trans_lt big
  have low := cofactor_height hp hn sqq cq top
  have bot : ∀ l : ℕ, l.Prime → (l:ℤ)∣(q:ℤ)^3*n → l<p := by
    intro l hl hd
    have lZ : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    rcases lZ.dvd_mul.mp hd with hq|hn'
    · exact top l hl (by exact_mod_cast lZ.dvd_of_dvd_pow hq)
    · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp hn')).trans_lt hn
  have reduced := cancel p _ hp ((le_max_left _ _).trans_lt big) low bot (by
    convert r using 1
    rw [eq]; push_cast; ring)
  exfalso
  have smaller : q<d := eq ▸ lt_mul_of_one_lt_left qpos hp.one_lt
  exact Nat.find_min some smaller ⟨qdv.trans dv,reduced⟩

theorem bounded_window_iff (sieve : SieveInput) {K : ℕ} (census : BoundedCensus (K+1)) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ Admissible n) ↔ CancellationWindow (3*K+1) := by
  constructor
  · intro global
    obtain ⟨B,step⟩ := (largest_prime_iff sieve).mp global
    exact ⟨B,fun p m hp hB _ => step p m hp hB⟩
  · exact of_bounded_census census

theorem window_124 (sieve : SieveInput) (census : BoundedCensus 42) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ Admissible n) ↔ CancellationWindow 124 :=
  bounded_window_iff sieve (K:=41) census

#print axioms cofactor_height
#print axioms of_bounded_census
#print axioms window_124
end ThreeCubesResearch.SquarefreeCubicApplication
