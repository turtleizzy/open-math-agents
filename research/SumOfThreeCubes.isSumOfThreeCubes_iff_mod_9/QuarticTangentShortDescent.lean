import QuarticTangentIndexForm
import ShortPrimeCubicCofactor
import TangentAtInfinity
import SecantRepulsion

/-! A lattice of index M has a short nonzero direction. Its tangent yields a
represented twist with a finite upper bound after removing the square M². -/
namespace ThreeCubesResearch.QuarticTangentShortDescent

open CubicPath CoprimeTangentTransfer QuarticTangentSquareLattice PrimeDenominatorForms
open ShortPrimeCubicCofactor TangentAtInfinity SecantRepulsion SumOfThreeCubes

def coefficientHeight (n a b c d : ℤ) :=
  (d*(b^3-a^3)).natAbs + (-3*a*b*c^2).natAbs + (n*d*(n*d^3-2*c^3)).natAbs

theorem nonzero_denominator {n a b c d : ℤ} (h : a^3+b^3+c^3=n*d^3)
    (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2) (hbc : b^2 ≠ c^2) {s t : ℤ} (ht : t≠0) :
    move n a b c d s t 3 ≠ 0 := by
  intro hz
  let u := d*b^2*s-a*c^2*t
  let v := -d*a^2*s-b*c^2*t
  let w := (a^3+b^3)*t
  have eq : u^3+v^3+w^3=d^2*(a^3+b^3)*move n a b c d s t 3 := by
    dsimp [u,v,w]
    rw [denominator]
    linear_combination (a^3+b^3)*(a^3+b^3-c^3+n*d^3)*t^3*h
  have orth : a^2*u+b^2*v+c^2*w=0 := by dsimp [u,v,w]; ring
  have zero := (zero_at_infinity hab hac hbc (by simpa [hz] using eq) orth).2.2
  have ab : a^3+b^3≠0 := by
    intro e
    have opp : a = -b := (show Odd 3 by decide).pow_injective (by linear_combination e)
    exact hab (by rw [opp]; ring)
  exact (mul_ne_zero ab ht) zero

theorem short_twist {n a b c d : ℤ} {M : ℕ} (h : a^3+b^3+c^3=n*d^3)
    (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2) (hbc : b^2 ≠ c^2)
    (hm : 1<M) (pair : (M:ℤ) ∣ a^3+b^3) (unit : IsCoprime (M:ℤ) (b^2*d)) :
    ∃ z : ℤ, z≠0 ∧ M^2*z.natAbs ≤ coefficientHeight n a b c d*M.sqrt^3 ∧
      IsSumOfThreeCubes (n*z^3) := by
  obtain ⟨k,lattice⟩ := integral_lattice h pair unit
  obtain ⟨s,t,tn,hs,ht,eq⟩ := short_slope_of_one_lt M hm (k:ZMod M)
  have ray : (M:ℤ) ∣ s-k*t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [eq])
  obtain ⟨j,hj⟩ := ray
  have sj : (M:ℤ)*j+k*t=s := by linarith only [hj]
  let P := move n a b c d s t
  have div (i : Fin 4) : (M:ℤ)^2 ∣ P i := by
    simpa only [sj] using lattice j t i
  obtain ⟨z,hz⟩ := div 3
  have zn : z≠0 := fun zz => nonzero_denominator h hab hac hbc tn (by simpa [zz] using hz)
  have m0 : (M:ℤ)≠0 := by exact_mod_cast (show M≠0 by omega)
  refine ⟨z,zn,?_,QuarticTangentIndexForm.of_common_content (pow_ne_zero 2 m0) P
    (move_on h s t) (fun i => div i.castSucc) hz⟩
  have val : form (d*(b^3-a^3)) (-3*a*b*c^2) 0 (n*d*(n*d^3-2*c^3)) s t = P 3 := by
    dsimp only [P]
    rw [denominator]
    unfold form
    ring
  have bound := height (d*(b^3-a^3)) (-3*a*b*c^2) 0 (n*d*(n*d^3-2*c^3)) s t hs ht
  simpa only [val,hz,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_zero,
    add_zero,coefficientHeight] using bound

/-- Every least denominator obeys this inequality at every eligible center. -/
theorem least_bound {n a b c d d₀ : ℤ} {M : ℕ} (h : a^3+b^3+c^3=n*d^3)
    (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2) (hbc : b^2 ≠ c^2)
    (hm : 1<M) (pair : (M:ℤ) ∣ a^3+b^3) (unit : IsCoprime (M:ℤ) (b^2*d))
    (dpos : 0 ≤ d₀) (least : LeastDenominator n d₀) :
    M^2*d₀.natAbs ≤ coefficientHeight n a b c d*M.sqrt^3 := by
  obtain ⟨z,zn,bound,x,y,w,eq⟩ := short_twist h hab hac hbc hm pair unit
  have le := least ![x,y,w] z zn eq.symm
  have le' : (d₀.natAbs:ℤ) ≤ z.natAbs := by simpa [Int.natCast_natAbs,abs_of_nonneg dpos] using le
  exact (Nat.mul_le_mul_left _ (by exact_mod_cast le')).trans bound

#print axioms short_twist
#print axioms least_bound
end ThreeCubesResearch.QuarticTangentShortDescent
