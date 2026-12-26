import Dec26PrimaryReciprocity

/-! An explicit cubic reciprocity condition on triples in the hard
classes. Compare Booker and Sutherland, On a question of Mordell, §3.
No restriction on the multiplicities of the primes in the level. -/
namespace ThreeCubesResearch.TripleReciprocity
open EisensteinResidual DyadicNorm CubicLocal

def factor (a b : ℤ) : Eis := ⟨-b,a-b⟩

def Hard (n : ℤ) := n%9=3 ∨ n%9=6
deriving Decidable

theorem norm_factor (a b : ℤ) : (factor a b).norm = a^2-a*b+b^2 := by
  rw [norm_formula]
  dsimp [factor]
  ring

theorem sum_factor (a b : ℤ) : (factor a b).norm*(a+b) = a^3+b^3 := by
  rw [norm_factor];ring

theorem hard_residues {a b z n : ℤ} (hd : Hard n) (eq : a^3+b^3+z^3=n) :
    3∣a-b ∧ ¬3∣a+b ∧ ¬3∣(factor a b).norm ∧ ¬3∣z := by
  have hm := congrArg (fun x:ℤ=>x%9) eq
  change (a^3+b^3+z^3)%9=n%9 at hm
  rw [Int.add_emod,Int.add_emod] at hm
  have ha := cubic a
  have hb := cubic b
  have hz := cubic z
  unfold Hard at hd
  have hr : 3∣a-b ∧ ¬3∣a+b ∧ ¬3∣z := by omega
  refine ⟨hr.1,hr.2.1,?_,hr.2.2⟩
  intro h
  have he : (3:ℤ)∣(a+b)^2 := by
    rw [show (a+b)^2=(factor a b).norm+3*(a*b) by rw [norm_factor];ring]
    exact dvd_add h (dvd_mul_right _ _)
  exact hr.2.1 (Int.prime_three.dvd_of_dvd_pow he)

theorem regular {n : ℤ} {C : Eis} {l : List ℕ}
    (hl : ∀ q∈l, Nat.Prime q) (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n)
    (cop : IsCoprime n C.norm) : Regular l C := by
  intro q hq
  have hp := hl q hq
  have dv : (q:ℤ)∣(l.prod:ℤ) := Int.ofNat_dvd.mpr (List.dvd_prod hq)
  have he : (q:ℤ)∣n := by rcases hn with h|h <;> rw [h] at dv <;> simpa using dv
  exact ⟨hp,(Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp
    (cop.of_isCoprime_of_dvd_left he)⟩

theorem factor_cubes {a b z n : ℤ} {l : List ℕ} (eq : a^3+b^3+z^3=n)
    (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n) : Cubes l (factor a b) := by
  intro p hp sp hd
  have h : (p:ℤ)∣n-z^3 := by
    rw [←eq,add_sub_cancel_right,←sum_factor]
    exact dvd_mul_of_dvd_left hd _
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at e
  rcases hn with hn|hn
  · exact ⟨z,by rw [←Int.cast_natCast,hn];linear_combination -e⟩
  · exact ⟨-z,by rw [←Int.cast_natCast,hn,Int.cast_neg];linear_combination e⟩

theorem on_list {a b z n : ℤ} {l : List ℕ} (hd : Hard n) (eq : a^3+b^3+z^3=n)
    (hl : ∀ q∈l, Nat.Prime q) (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n)
    (cop : IsCoprime n (a^2-a*b+b^2)) : Balanced l (factor a b) := by
  obtain ⟨hi,_,h3,_⟩ := hard_residues hd eq
  rw [←norm_factor] at cop
  exact primary_reciprocity (regular hl hn cop) (factor_cubes eq hn) h3 hi

theorem on_level {a b z n : ℤ} (hd : Hard n) (eq : a^3+b^3+z^3=n)
    (cop : IsCoprime n (a^2-a*b+b^2)) :
    Balanced n.natAbs.primeFactorsList (factor a b) := by
  have nz : n.natAbs≠0 := by unfold Hard at hd;omega
  apply on_list hd eq (fun q hq => Nat.prime_of_mem_primeFactorsList hq) _ cop
  rw [Nat.prod_primeFactorsList nz]
  rcases Int.natAbs_eq n with h|h <;> omega

end ThreeCubesResearch.TripleReciprocity
