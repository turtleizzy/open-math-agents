import PrimeDenominatorClasses
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Cancellation at 3 with unbounded prime cofactors on the matching and
zero branches of the unique integral coordinate. The prime-values theorem
is the explicit analytic input. -/

namespace ThreeCubesResearch.RamifiedPrimeCores
open Polynomial SumOfThreeCubes PrimeDenominatorForms PrimeDenominatorClasses

private theorem irred (a b c : ℤ) (hn : a≠0)
    (local13 : ∀ r : ZMod 13, r^3+(b:ZMod 13)*r^2+(a:ZMod 13)*c*r+(a:ZMod 13)^2*9≠0) :
    Irreducible (polynomial a b c 9) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have an : (a:ℚ)≠0 := by exact_mod_cast hn
    rw [show (polynomial a b c 9).natDegree=3 by unfold polynomial; compute_degree!]; decide
  intro r h
  have e : (a:ℚ)*r^3+(b:ℚ)*r^2+(c:ℚ)*r+9=0 := by simpa [polynomial,IsRoot] using h
  let f : ℤ[X] := X^3+C b*X^2+C (a*c)*X+C (a^2*9)
  have root : f.aeval ((a:ℚ)*r)=0 := by
    simp [f,show (aeval ((a:ℚ)*r)) (9:ℤ[X])=(9:ℚ) from map_ofNat _ _]
    linear_combination (a:ℚ)^2*e
  obtain ⟨v,hv,_⟩ := exists_integer_of_is_root_of_monic (show f.Monic by dsimp [f]; monicity!) root
  change (a:ℚ)*r=(v:ℚ) at hv
  rw [hv] at root
  have ev : v^3+b*v^2+(a*c)*v+a^2*9=0 := by
    have eq : (v:ℚ)^3+(b:ℚ)*v^2+((a:ℚ)*c)*v+(a:ℚ)^2*9=0 := by
      simpa [f,show (aeval (v:ℚ)) (9:ℤ[X])=(9:ℚ) from map_ofNat _ _] using root
    exact_mod_cast eq
  exact local13 v (by exact_mod_cast congrArg (Int.castRingHom (ZMod 13)) ev)

private theorem prime_forms (analytic : TranslatedPrimeValues) {ε a b c : ℤ} (sign : ε^2=1)
    (forms : (a= -2 ∧ b=3 ∧ c=9) ∨ (a=133 ∧ b=255 ∧ c=225)) (bound : ℕ) :
    ∃ (p : ℕ) (s k : ℤ), p.Prime ∧ bound < p ∧ s≡ε [ZMOD 3] ∧
      (p:ℤ)=form a b c 9 s k ∧ (p:ℤ)≡ε [ZMOD 3] := by
  have hn : a≠0 := by rcases forms with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  have cop : IsCoprime a 9 := by rcases forms with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> apply Int.isCoprime_iff_gcd_eq_one.2 <;> decide
  have test : ∀ r : ZMod 13, r^3+(b:ZMod 13)*r^2+(a:ZMod 13)*c*r+(a:ZMod 13)^2*9≠0 := by
    rcases forms with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  have nf (q : ℕ) (hq : q.Prime) : ∃ i j : ℤ, ¬(q:ℤ)∣form a b c 9 (ε+3*i) (0+3*j) := by
    by_cases h : (q:ℤ)∣form a b c 9 (ε+3*0) (0+3*0)
    · refine ⟨0,1,?_⟩; intro bad
      have cop2 : IsCoprime (form a b c 9 (ε+3*0) (0+3*0)) (form a b c 9 (ε+3*0) (0+3*1)) := by
        apply Int.isCoprime_iff_gcd_eq_one.2
        rcases forms with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rcases sq_eq_one_iff.mp sign with rfl|rfl <;> decide
      exact (Int.prime_iff_natAbs_prime.2 (by simpa using hq) : Prime (q:ℤ)).not_isUnit (cop2.isUnit_of_dvd' h bad)
    exact ⟨0,0,h⟩
  obtain ⟨p,i,j,pp,hi,hp⟩ := analytic a b c 9 hn cop (irred _ _ _ hn test) 3 ε 0 (by decide) (by exact nf) bound
  refine ⟨p,ε+3*i,3*j,pp,hi,(show (ε+3*i)%3=ε%3 by omega),by simpa using hp.symm,?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).1
  rw [←hp]; unfold form; push_cast
  rw [show (3:ZMod 3)=0 by decide]
  rcases forms with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rcases sq_eq_one_iff.mp sign with rfl|rfl <;> norm_num <;> decide

/-- `w` can have the required residue in the integral output. The
numerators `−4s,−5s` are opposite nonzero residues at the ramified prime. -/
theorem matching (analytic : TranslatedPrimeValues) {ε : ℤ} (sign : ε^2=1) (bound : ℕ) :
    ∃ (p : ℕ) (s w : ℤ), p.Prime ∧ bound < p ∧ (p:ℤ)≡ε [ZMOD 3] ∧
      ¬3∣s ∧ w≡ε [ZMOD 3] ∧ 27*(3*(p:ℤ))=(-4*s)^3+(-5*s)^3+(3*w)^3 ∧
      3*(p:ℤ)=s^3+(-2*s)^3+w^3 := by
  obtain ⟨p,s,k,pp,hi,hs,hp,hmod⟩ := prime_forms analytic sign (.inl ⟨rfl,rfl,rfl⟩) bound
  change (p:ℤ)=form (-2) 3 9 9 s k at hp
  let w := s+3*k
  refine ⟨p,s,w,pp,hi,hmod,?_,?_,?_,?_⟩
  · change s%3=ε%3 at hs; rcases sq_eq_one_iff.mp sign with rfl|rfl <;> omega
  · change s%3=ε%3 at hs; change w%3=ε%3; dsimp [w]; omega
  · dsimp [w]; unfold form at hp; linear_combination 81*hp
  · dsimp [w]; unfold form at hp; linear_combination 3*hp

/-- The integral input coordinate `w=3k` is unavailable to any integral
output for these targets. Both residue signs occur at unbounded prime cofactors. -/
theorem zero (analytic : TranslatedPrimeValues) {ε : ℤ} (sign : ε^2=1) (bound : ℕ) :
    ∃ (p : ℕ) (s k : ℤ), p.Prime ∧ bound < p ∧ (p:ℤ)≡ε [ZMOD 3] ∧ ¬3∣s ∧
      27*(3*(p:ℤ))=(5*s-15*k)^3+(22*s+15*k)^3+(9*k)^3 ∧
      3*(p:ℤ)=(-2*s-9*k)^3+(4*s+9*k)^3+(7*s+3*k)^3 := by
  obtain ⟨p,s,k,pp,hi,hs,hp,hmod⟩ := prime_forms analytic sign (.inr ⟨rfl,rfl,rfl⟩) bound
  change (p:ℤ)=form 133 255 225 9 s k at hp
  refine ⟨p,s,k,pp,hi,hmod,?_,?_,?_⟩
  · change s%3=ε%3 at hs; rcases sq_eq_one_iff.mp sign with rfl|rfl <;> omega
  · unfold form at hp; linear_combination 81*hp
  · unfold form at hp; linear_combination 3*hp

end ThreeCubesResearch.RamifiedPrimeCores
