import mixed_terminal_global_density
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

namespace ThreeCubesResearch.MixedTerminalGlobalThue
open ThreeCubesResearch.MixedTerminalGlobalDensity Polynomial

private theorem no_flex_root (r : ℚ) : r^3-3*r+1≠0 := by
  intro e
  rw [← r.num_div_den] at e
  have den : (r.den:ℚ)≠0 := by exact_mod_cast r.den_ne_zero
  field_simp at e
  have h : r.num^3-3*r.num*(r.den:ℤ)^2+(r.den:ℤ)^3=0 := by
    exact_mod_cast (show (r.num:ℚ)^3-3*r.num*(r.den:ℚ)^2+(r.den:ℚ)^3=0 by linear_combination e)
  have z : (r.num:ZMod 2)^3-3*r.num*(r.den:ZMod 2)^2+(r.den:ZMod 2)^3=0 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 2)) h
  have tab : ∀ a b : ZMod 2, a^3-3*a*b^2+b^3=0 → a=0 ∧ b=0 := by decide +kernel
  obtain ⟨a,b⟩ := tab _ _ z
  have ha : 2 ∣ r.num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp a)
  have hb : 2 ∣ r.den := (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp b
  exact (by decide : ¬2∣(1:ℕ)) (r.reduced ▸ Nat.dvd_gcd ha hb)

theorem no_rational_root (k r : ℚ) : thue k r 1≠0 := by
  intro eq
  unfold thue at eq
  by_cases rn : r=0
  · norm_num [rn] at eq
  let x := (r-3*k)/2+3*r*k^3
  let y := (r+3*k)/2-3*r*k^3
  let z := 1-3*r*k^2
  have hsum : x+y=r := by dsimp [x,y];ring
  have cubes : x^3+y^3+z^3=0 := by
    dsimp [x,y,z]
    linear_combination eq/4
  have hz : z≠0 := by
    intro z0
    have inv : x= -y := (show Odd 3 by decide).pow_injective (by linear_combination cubes - z^2*z0)
    exact rn (by linarith)
  have rest : x=0 ∨ y=0 := by
    by_contra! bad
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x y (-z) bad.1 bad.2
      (neg_ne_zero.mpr hz) (by linear_combination cubes)
  have zr : z= -r := by
    apply (show Odd 3 by decide).pow_injective
    rcases rest with h|h
    · rw [h,zero_add] at hsum
      rw [h,hsum] at cubes
      linear_combination cubes
    · rw [h,add_zero] at hsum
      rw [h,hsum] at cubes
      linear_combination cubes
  dsimp [z] at zr
  exact no_flex_root r (by linear_combination eq-3*zr)

theorem irreducible (k : ℚ) : Irreducible (X^3-C (9*k^2)*X+4 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have e : (X^3-C (9*k^2)*X+4 : ℚ[X]).natDegree=3 := by compute_degree!
    rw [e];decide
  intro r hr
  apply no_rational_root k r
  simpa [thue,IsRoot,mul_assoc] using hr

theorem gap_identity {R : Type*} [CommRing R] (n m p q ρ L : R)
    (level : 108*n=q^6*ρ^3+(q*L+2*ρ*p^2)^2*(4*q*L-ρ*p^2))
    (coordinate : 3*m=q*L+2*ρ*p^2) :
    108*(n-m^3)=ρ*((q^3*ρ)^2-(9*m*p)^2) := by
  have l : q*L=3*m-2*ρ*p^2 := by linear_combination -coordinate
  rw [show 4*q*L=4*(q*L) by ring,l] at level
  linear_combination level

/-- The discriminant of the binary form in the integral lattice coordinates. -/
theorem lattice_discriminant {R : Type*} [CommRing R] (p q : R) :
    let a := q^6-4*p^6
    let b := 12*p^4*q
    let c := 15*p^2*q^2
    let d := 4*q^3
    b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d =
      108*q^12*(27*p^6-4*q^6) := by dsimp;ring

#print axioms no_rational_root
#print axioms irreducible
#print axioms gap_identity
#print axioms lattice_discriminant

end ThreeCubesResearch.MixedTerminalGlobalThue
