import RamifiedPrimeDirectionSquare
import Mathlib

/-! A split line permits a common denominator dividing its leading coefficient
and the smaller of two explicit integer factors. This applies to composite
leading coefficients. -/
namespace ThreeCubesResearch.RamifiedCompositeDirection
open RamifiedPrimeDirectionSquare SumOfThreeCubes

theorem small_factors {L M N S : ℤ} (square : S^2=M^2-4*L*N) :
    ∃ r s : ℤ, r+s=M ∧ r*s=L*N ∧ |M| *|s|≤2*|L*N| := by
  have par : (2:ℤ)∣M+S := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast
    have z := congrArg (fun x : ℤ => (x:ZMod 2)) square
    push_cast at z
    have four : (4:ZMod 2)=0 := by decide
    rw [four,zero_mul,zero_mul,sub_zero] at z
    exact (show ∀ x y : ZMod 2, y^2=x^2 → x+y=0 by decide) _ _ z
  obtain ⟨u,hu⟩ := par
  let v := M-u
  have sum : u+v=M := by dsimp [v];ring
  have hs : S=2*u-M := by omega
  rw [hs] at square
  have prod : u*v=L*N := by dsimp [v];nlinarith only [square]
  have bounded (r s : ℤ) (add : r+s=M) (mul : r*s=L*N) (order : |s|≤|r|) :
      |M| *|s|≤2*|L*N| := by
    rw [←add,←mul,abs_mul]
    have hi := mul_le_mul_of_nonneg_right (abs_add_le r s) (abs_nonneg s)
    have low := mul_le_mul_of_nonneg_right order (abs_nonneg s)
    linarith
  rcases le_total |v| |u| with h | h
  · exact ⟨u,v,sum,prod,bounded u v sum prod h⟩
  · have hs : v+u=M := (add_comm ..).trans sum
    have hp : v*u=L*N := (mul_comm ..).trans prod
    exact ⟨v,u,hs,hp,bounded v u hs hp h⟩

theorem common_denominator {L M N r s : ℤ} (nz : L≠0) (sum : r+s=M) (prod : r*s=L*N) :
    ∃ d w : ℤ, 0<d ∧ d∣L ∧ d∣s ∧ L*w^2+M*w*d+N*d^2=0 := by
  let d : ℤ := Int.gcd L s
  let m := Int.gcdA L s
  let k := Int.gcdB L s
  have eq : d=L*m+s*k := Int.gcd_eq_gcd_ab ..
  let w := -r*m-N*k
  have left : L*w+r*d=0 := by dsimp [w];rw [eq];linear_combination k*prod
  have right : s*w+N*d=0 := by dsimp [w];rw [eq];linear_combination -m*prod
  have dz : d≠0 := by
    intro zero
    have div : d∣L := Int.gcd_dvd_left ..
    rw [zero,zero_dvd_iff] at div
    exact nz div
  refine ⟨d,w,lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm dz),Int.gcd_dvd_left ..,Int.gcd_dvd_right ..,?_⟩
  rw [←sum]
  linear_combination w*left+d*right

theorem scaled (n a b c u l h d w : ℤ)
    (source : a^3+(-a+9*b)^3+(3*c)^3=27*n) (unit : ¬(3:ℤ)∣l)
    (root : leading u l h*w^2+middle a b c u l h*w*d+constant a b c u l h*d^2=0) :
    IsSumOfThreeCubes (n*d^3) := by
  apply RamifiedPrimeDirectionSquare.represents (n*d^3) (a*d) (b*d) (c*d) u l h w
  · linear_combination d^3*source
  · exact unit
  · unfold middle constant at *
    linear_combination root

theorem residual (n a b c u l h S : ℤ)
    (source : a^3+(-a+9*b)^3+(3*c)^3=27*n) (unit : ¬(3:ℤ)∣l)
    (nz : leading u l h≠0) (cn : constant a b c u l h≠0)
    (square : S^2=(middle a b c u l h)^2-4*leading u l h*constant a b c u l h) :
    ∃ d : ℤ, 0<d ∧ d∣leading u l h ∧
      |middle a b c u l h| *d≤2*|leading u l h*constant a b c u l h| ∧
      IsSumOfThreeCubes (n*d^3) := by
  obtain ⟨r,s,sum,prod,bound⟩ := small_factors square
  obtain ⟨d,w,dp,dl,ds,root⟩ := common_denominator nz sum prod
  have sn : s≠0 := right_ne_zero_of_mul (prod ▸ mul_ne_zero nz cn)
  have size : d≤|s| := by
    rw [←abs_of_pos dp]
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr sn) (Int.natAbs_dvd_natAbs.mpr ds)))
  exact ⟨d,dp,dl,(mul_le_mul_of_nonneg_left size (abs_nonneg _)).trans bound,
    scaled n a b c u l h d w source unit root⟩

#print axioms small_factors
#print axioms common_denominator
#print axioms scaled
#print axioms residual
end ThreeCubesResearch.RamifiedCompositeDirection
