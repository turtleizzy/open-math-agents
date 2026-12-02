import PrimeCofactorTargets

/-! Three distinct representations with a common third coordinate, specialized
at a prime and retained for unbounded prime values of the same binary cubic. -/

namespace ThreeCubesResearch.PrimeCofactorMultiplicityExample

open PrimeDenominatorClasses PrimeDenominatorForms PrimeCofactorTargets

/-- The same third coordinate works in all three representations. -/
def CommonThird (p u z : ℤ) : Prop :=
  (305*u)^3+(284*u)^3+z^3=114*p ∧
  (368*u)^3+(113*u)^3+z^3=114*p ∧
  (758*u)^3+(-727*u)^3+z^3=114*p

theorem common_third (u v : ℤ) :
    CommonThird (form 449755 1083 (-6498) 12996 u v) u (-19*u+114*v) := by
  unfold CommonThird form
  constructor
  · ring
  · constructor <;> ring

/-- The coordinate sums distinguish the three unordered triples. -/
theorem inequivalent {u : ℤ} (hu : u ≠ 0) (z : ℤ) :
    305*u+284*u+z ≠ 368*u+113*u+z ∧
    305*u+284*u+z ≠ 758*u+-727*u+z ∧
    368*u+113*u+z ≠ 758*u+-727*u+z := by
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem prime_specialization :
    Nat.Prime 22956041 ∧ CommonThird 22956041 (-1) 1387 ∧
    form 449755 1083 (-6498) 12996 (-1) 12=22956041 := by
  constructor
  · norm_num1
  · norm_num [CommonThird, form]

/-- A smaller prime cofactor with three representations of its own. -/
theorem small_example :
    Nat.Prime 149 ∧
    (-53:ℤ)^3+(-8)^3+55^3=114*149 ∧
    (-50:ℤ)^3+(-29)^3+55^3=114*149 ∧
    (-158:ℤ)^3+97^3+145^3=114*149 ∧
    Nat.gcd 53 8=1 ∧ Nat.gcd 50 29=1 ∧ Nat.gcd 158 97=1 := by
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
/-- The fourth pair comes from a rational point with denominator 43 on the
same two-cube curve as the first three. The strict order of the pair sums
distinguishes the four triples after any permutation of coordinates. -/
theorem four_prime_specialization :
    Nat.Prime 735451477 ∧
    (13115:ℤ)^3+12212^3+(-15865)^3=114*735451477 ∧
    (15824:ℤ)^3+4859^3+(-15865)^3=114*735451477 ∧
    (32594:ℤ)^3+(-31261)^3+(-15865)^3=114*735451477 ∧
    (17462:ℤ)^3+(-10765)^3+(-15865)^3=114*735451477 ∧
    (32594:ℤ)-31261<17462-10765 ∧ (17462:ℤ)-10765<15824+4859 ∧
    (15824:ℤ)+4859<13115+12212 ∧
    Nat.gcd (Nat.gcd 13115 12212) 15865=1 ∧
    Nat.gcd (Nat.gcd 15824 4859) 15865=1 ∧
    Nat.gcd (Nat.gcd 32594 31261) 15865=1 ∧
    Nat.gcd (Nat.gcd 17462 10765) 15865=1 := by
  constructor
  · norm_num1
  · decide

/-- The analytic input is the translated prime-values theorem. A squarefree
target makes every triple representing it primitive. -/
theorem unbounded (pv : TranslatedPrimeValues) (L : ℕ) :
    ∃ (p : ℕ) (u z : ℤ), p.Prime ∧ L<p ∧ (p : ZMod 114)=25 ∧
      Squarefree (114*p) ∧ u≠0 ∧ CommonThird p u z := by
  have ir := cofactor_irred (N:=114) (a:=305) (b:=284) (c:=-19) (g:=449755)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num1 at ir
  have cop : IsCoprime (449755:ℤ) 12996 := ⟨4063,-140609,by norm_num⟩
  have unit : IsCoprime (114:ℤ) (form 449755 1083 (-6498) 12996 1 0) :=
    ⟨161754,-41,by norm_num [form]⟩
  obtain ⟨p,u,v,hp,hL,hr,hF⟩ :=
    prime_at_residue pv (by norm_num : (449755:ℤ)≠0) cop ir 114 (by decide) 1 0 unit
      (max L 114)
  have congr : (p:ZMod 114)=25 := hr.trans (by decide)
  have hu : u≠0 := by
    intro h
    have eq : ((form 449755 1083 (-6498) 12996 u v:ℤ) : ZMod 114)=25 := by
      rw [hF]
      exact congr
    norm_num [h,form] at eq
    rw [show (12996:ZMod 114)=0 by decide,zero_mul] at eq
    exact (by decide : (0:ZMod 114)≠25) eq
  have hp114 : ¬p∣114 := by
    intro h
    have bound := Nat.le_of_dvd (by decide : 0<114) h
    omega
  have sf114 : Squarefree (114:ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 6 19)).2
      ⟨(Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).2
        ⟨Nat.prime_two.prime.squarefree,Nat.prime_three.prime.squarefree⟩,
        (by decide : Nat.Prime 19).prime.squarefree⟩
  have squarefree : Squarefree (114*p) := (Nat.squarefree_mul
    (hp.coprime_iff_not_dvd.2 hp114).symm).2 ⟨sf114, hp.prime.squarefree⟩
  exact ⟨p,u,-19*u+114*v,hp,by omega,congr,squarefree,hu,hF ▸ common_third u v⟩

#print axioms unbounded
#print axioms prime_specialization
#print axioms inequivalent
#print axioms small_example
#print axioms four_prime_specialization
end ThreeCubesResearch.PrimeCofactorMultiplicityExample
