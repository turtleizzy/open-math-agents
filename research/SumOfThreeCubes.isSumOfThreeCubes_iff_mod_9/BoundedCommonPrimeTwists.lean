import RoughCubicFiniteExclusions
import FiniteCommonTwistDescent
import PrimeTwistRational
import SquarefreeMertensReference

/-! Arbitrarily many distinct prime denominators on one unrepresented
cube twist, with polynomial control relative to every selected prime. -/
noncomputable section
namespace ThreeCubesResearch.BoundedCommonPrimeTwists
open Finset SumOfThreeCubes PrimeDenominatorForms GreedyCubeTwists
  FiniteCommonTwistDescent CubicHarmonicRoughRows SquarefreeMertensBlocks
open scoped Classical

theorem supply (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) (B L : ℕ) : ∃Y : ℕ,L<Y ∧ 1<Y ∧ Supply n Y B := by
  obtain ⟨a,b,c,d,ha,cop,irr,repr⟩ := of_admissible adm no
  obtain ⟨Y,large,yp,ready⟩ := RoughCubicFiniteExclusions.uniform classical_mertens ha cop irr B L
  refine ⟨Y,large,yp,?_⟩
  intro S count good
  obtain ⟨z,_,nz,sq,small,lge,avoid⟩ := ready S count good
  let f := val a b c d z
  refine ⟨f.natAbs,Int.natAbs_pos.mpr nz,sq,small,?_,lge,avoid⟩
  have h := repr z.1 z.2
  change IsSumOfThreeCubes (f^3*n) at h
  change IsSumOfThreeCubes ((f.natAbs:ℤ)^3*n)
  rw [Int.natCast_natAbs]
  rcases abs_choice f with e|e
  · rw [e];exact h
  · rw [e];obtain ⟨x,y,z,eq⟩ := h
    exact ⟨-x,-y,-z,by linear_combination -eq⟩

theorem many (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) (h L : ℕ) :
    ∃Y q : ℕ,∃P : Finset ℕ,max (max L 3) n.natAbs<Y ∧ Family n Y h q P ∧
      ∀p∈P,let m := (q:ℤ)^3*n
        (¬IsSumOfThreeCubes m) ∧ ¬(p:ℤ)∣m ∧ m.natAbs<p^(126*h+1) ∧ PrimeTwistRational.AtPrime m p := by
  obtain ⟨Y,large,yp,s⟩ := supply n adm no (42*h) (max (max L 3) n.natAbs)
  obtain ⟨q,P,f⟩ := construct no yp s h le_rfl
  refine ⟨Y,q,P,large,f,?_⟩
  intro p hp
  obtain ⟨pr,yl,_,cp,rep⟩ := f.primes _ hp
  have nq : n.natAbs<p := (le_max_right ..).trans_lt (large.trans yl)
  have nn : n≠0 := by rintro rfl;exact no ⟨0,0,0,by norm_num⟩
  have pn : ¬p∣n.natAbs := fun dv => (not_le.mpr nq) (Nat.le_of_dvd (Int.natAbs_pos.mpr nn) dv)
  have pq : ¬p∣q := pr.coprime_iff_not_dvd.mp cp.symm
  have ub : q≤p^(42*h) := f.size.trans (Nat.pow_le_pow_left yl.le _)
  have ht : q^3*n.natAbs<p^(126*h+1) := calc
    _ < (p^(42*h))^3*p := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left ub _) nq (pow_pos (pow_pos pr.pos _) _)
    _ = _ := by rw [←pow_mul,pow_succ];congr 2;omega
  refine ⟨f.absent,?_,by simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using ht,
    PrimeTwistRational.simultaneous pr f.absent rep⟩
  intro div
  have dk := Int.natCast_dvd.mp div
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at dk
  exact (pr.dvd_mul.mp dk).elim (fun d => pq (pr.dvd_of_dvd_pow d)) pn

#print axioms many
end ThreeCubesResearch.BoundedCommonPrimeTwists
