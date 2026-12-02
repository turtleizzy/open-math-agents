import CubicCancellation
import Mathlib.Data.Nat.Squarefree

/-! A primitive squarefree-value sieve for binary cubics reduces the
three-cubes conjecture to cancellation of the first power of a single
sufficiently large prime at a target prime to it. -/
namespace ThreeCubesResearch.SquarefreeCubicApplication
open SumOfThreeCubes CubicPath TangentPencil PrimeDenominatorForms

def SieveInput : Prop := ∀ a b c d : ℤ, a≠0 → IsCoprime a d →
    Irreducible (polynomial a b c d) → ∀ L : ℕ,
      ∃ u v : ℕ, u.Coprime v ∧ form a b c d u v ≠ 0 ∧
        Squarefree (form a b c d u v).natAbs ∧
        ∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣form a b c d u v

def Admissible (n : ℤ) := ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])

/-- For an integral target, the trivial choice D=1 is allowed. In every case
each of the three displayed coordinates is individually reduced. -/
theorem exists_reduced (sieve : SieveInput) (n : ℤ) (hn : Admissible n) (L : ℕ) :
    ∃ (D : ℕ) (q : Fin 3 → ℤ), 0<D ∧ Squarefree D ∧
      (∀ p : ℕ, p.Prime → p∣D → L<p ∧ ¬(p:ℤ)∣n) ∧
      q 0^3+q 1^3+q 2^3=n*(D:ℤ)^3 ∧ ∀ i, IsCoprime (D:ℤ) (q i) := by
  by_cases integral : IsSumOfThreeCubes n
  · obtain ⟨x,y,z,eq⟩ := integral
    refine ⟨1,![x,y,z],by decide,squarefree_one,?_,?_,?_⟩
    · intro p hp dv; exact False.elim (hp.not_dvd_one dv)
    · simpa using eq.symm
    · intro i; exact isCoprime_one_left
  have nz : n≠0 := fun h => integral (h ▸ ⟨0,0,0,by norm_num⟩)
  obtain ⟨A,B,C,E,R,hr,ha,coprime,irr,on,bound⟩ := CubicCancellation.bounded_family hn integral
  let limit := max L (max n.natAbs R.natAbs)
  obtain ⟨u,v,uv,neq,sq,sift⟩ := sieve (A 3) (B 3) (C 3) (E 3) ha coprime irr limit
  let W := atBinary A B C E (u:ℤ) (v:ℤ)
  let d := W 3
  have d0 : d≠0 := neq
  have dsq : Squarefree d.natAbs := sq
  have uv' : IsCoprime (u:ℤ) (v:ℤ) := by exact_mod_cast Nat.isCoprime_iff_coprime.mpr uv
  have large (p : ℕ) (hp : p.Prime) (hpd : p∣d.natAbs) : limit<p := by
    by_contra! bad
    apply sift p hp bad
    exact Int.natCast_dvd.mpr hpd
  have good (p : ℕ) (hp : p.Prime) (hpd : p∣d.natAbs) : L<p ∧ ¬(p:ℤ)∣n := by
    have big := large p hp hpd
    refine ⟨lt_of_le_of_lt (le_max_left _ _) big,?_⟩
    intro dv
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp dv)
    exact (not_lt_of_ge le) ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt big))
  have reduced (i : Fin 3) : IsCoprime d (W i.castSucc) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p hp hpd hpn
    have dv := bound u v p uv' (Int.natCast_dvd.mpr hpd) i (Int.natCast_dvd.mpr hpn)
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) (Int.natCast_dvd.mp dv)
    exact (not_lt_of_ge le) ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (large p hp hpd)))
  have eq : W 0^3+W 1^3+W 2^3=n*d^3 := on u v
  have signs : (d.natAbs:ℤ)=d ∨ (d.natAbs:ℤ)= -d := by rw [Int.natCast_natAbs]; exact abs_choice d
  rcases signs with sign|sign
  · exact ⟨d.natAbs,fun i => W i.castSucc,Int.natAbs_pos.mpr d0,dsq,good,
      by change W 0^3+W 1^3+W 2^3=n*(d.natAbs:ℤ)^3; rw [sign]; exact eq,fun i => sign.symm ▸ reduced i⟩
  · refine ⟨d.natAbs,fun i => -W i.castSucc,Int.natAbs_pos.mpr d0,dsq,good,?_,?_⟩
    · change (-W 0)^3+(-W 1)^3+(-W 2)^3=n*(d.natAbs:ℤ)^3
      rw [sign]; linear_combination -eq
    · intro i; rw [sign]; obtain ⟨s,t,h⟩ := reduced i; exact ⟨-s,-t,by linear_combination h⟩

def LargePrimeCancellation : Prop :=
  ∃ B : ℕ, ∀ (p : ℕ) (m : ℤ), p.Prime → B<p → ¬(p:ℤ)∣m →
    IsSumOfThreeCubes ((p:ℤ)^3*m) → IsSumOfThreeCubes m

theorem clear_squarefree {B : ℕ} (cancel : ∀ (p : ℕ) (m : ℤ), p.Prime → B<p →
    ¬(p:ℤ)∣m → IsSumOfThreeCubes ((p:ℤ)^3*m) → IsSumOfThreeCubes m)
    (n : ℤ) (D : ℕ) (positive : 0<D) (sq : Squarefree D)
    (good : ∀ p : ℕ, p.Prime → p∣D → B<p ∧ ¬(p:ℤ)∣n)
    (rep : IsSumOfThreeCubes ((D:ℤ)^3*n)) : IsSumOfThreeCubes n := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases one : D=1
    · simpa [one] using rep
    let p := D.minFac
    have prime : p.Prime := Nat.minFac_prime one
    obtain ⟨q,eq⟩ := Nat.minFac_dvd D
    change D=p*q at eq
    have qp : 0<q := by
      by_contra! hq
      have q0 : q=0 := Nat.eq_zero_of_le_zero hq
      rw [q0,mul_zero] at eq
      omega
    have less : q<D := eq ▸ lt_mul_of_one_lt_left qp prime.one_lt
    have pg := good p prime (eq ▸ dvd_mul_right p q)
    have pq : ¬p∣q := by
      intro dv
      have d2 : p*p∣D := eq ▸ Nat.mul_dvd_mul_left p dv
      exact prime.not_isUnit (sq p d2)
    have pZ : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using prime)
    have no : ¬(p:ℤ)∣(q:ℤ)^3*n := by
      intro dv
      rcases pZ.dvd_mul.mp dv with q3|dn
      · exact pq (by exact_mod_cast pZ.dvd_of_dvd_pow q3)
      · exact pg.2 dn
    have sq' := sq.squarefree_of_dvd (show q∣D from eq ▸ dvd_mul_left q p)
    apply ih q less qp sq' (fun t ht htq => good t ht (htq.trans (eq ▸ dvd_mul_left q p)))
    apply cancel p _ prime pg.1 no
    convert rep using 1
    rw [eq]; push_cast; ring

theorem of_large_prime_cancellation (sieve : SieveInput) (h : LargePrimeCancellation) :
    type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9 := by
  obtain ⟨B,cancel⟩ := h
  intro n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun hn => ?_⟩
  obtain ⟨D,q,pos,sq,good,eq,_⟩ := exists_reduced sieve n hn B
  exact clear_squarefree cancel n D pos sq good ⟨q 0,q 1,q 2,by rw [mul_comm,←eq]⟩

private theorem admissible_of_scaled (p : ℕ) (prime : p.Prime) (large : 3<p) (n : ℤ)
    (h : IsSumOfThreeCubes ((p:ℤ)^3*n)) : Admissible n := by
  have np : ¬3∣p := fun dv => large.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv)
  have pd : (p:ZMod 9).val%3≠0 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 3∣9)]
    exact fun bad => np (Nat.dvd_of_mod_eq_zero bad)
  have necessity := mod_9_of_isSumOfThreeCubes _ h
  have a : (p:ZMod 9)^3*(n:ZMod 9)≠4 ∧ (p:ZMod 9)^3*(n:ZMod 9)≠5 := by
    constructor <;> intro bad
    · exact necessity (Or.inl ((ZMod.intCast_eq_intCast_iff _ 4 9).mp (by simpa using bad)))
    · exact necessity (Or.inr ((ZMod.intCast_eq_intCast_iff _ 5 9).mp (by simpa using bad)))
  have finite : ∀ u v : ZMod 9, u.val%3≠0 → u^3*v≠4 → u^3*v≠5 → v≠4 ∧ v≠5 := by decide +kernel
  have z := finite (p:ZMod 9) (n:ZMod 9) pd a.1 a.2
  rintro (h4|h5)
  · exact z.1 (by simpa using (ZMod.intCast_eq_intCast_iff ..).mpr h4)
  · exact z.2 (by simpa using (ZMod.intCast_eq_intCast_iff ..).mpr h5)

theorem large_prime_iff (sieve : SieveInput) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ Admissible n) ↔ LargePrimeCancellation := by
  constructor
  · intro h
    exact ⟨3,fun p m prime large _ rep => (h m).mpr (admissible_of_scaled p prime large m rep)⟩
  · exact of_large_prime_cancellation sieve

#print axioms exists_reduced
#print axioms clear_squarefree
#print axioms large_prime_iff
end ThreeCubesResearch.SquarefreeCubicApplication
