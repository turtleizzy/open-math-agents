import TangentThreeCubeNecessity
import Mathlib

/-! A split quadratic in an aligned prime-power direction produces an
actual integral point from a denominator-three source. -/
namespace ThreeCubesResearch.RamifiedPrimeDirectionSquare
open SumOfThreeCubes

def leading {R : Type*} [CommRing R] (u l h : R) := u^2*l-3*u*l^2+3*l^3+3*h^3
def middle {R : Type*} [CommRing R] (a b c u l h : R) :=
  -3*a*l^2+2*a*l*u+27*b*l^2-18*b*l*u+3*b*u^2+9*c*h^2
def constant {R : Type*} [CommRing R] (a b c u l h : R) :=
  a^2*l-18*a*b*l+6*a*b*u+81*b^2*l-27*b^2*u+9*c^2*h

theorem polynomial {R : Type*} [CommRing R] (a b c u l h t : R) :
    (a+t*u)^3+(-a+9*b+t*(-u+3*l))^3+(3*c+t*(3*h))^3 =
    a^3+(-a+9*b)^3+(3*c)^3+
    9*t*(leading u l h*t^2+middle a b c u l h*t+constant a b c u l h) ∧
    u^3+(-u+3*l)^3+(3*h)^3=9*leading u l h := by
  constructor <;> dsimp [leading,middle,constant] <;> ring

theorem residue (a b c u l h t : ZMod 3) :
    leading u l h*t^2+middle a b c u l h*t+constant a b c u l h=l*(a+u*t)^2 := by
  have ch : (3:ZMod 3)=0 := by decide
  dsimp [leading,middle,constant]
  linear_combination (-u*l^2*t^2+l^3*t^2+h^3*t^2-a*l^2*t+9*b*l^2*t-6*b*l*u*t+b*u^2*t+3*c*h^2*t
    -6*a*b*l+2*a*b*u+27*b^2*l-9*b^2*u+3*c^2*h)*ch

theorem integer_root (q : ℤ) (k : ℕ) (A B S : ℤ) (prime : Prime q)
    (unit : ¬q∣B) (square : S^2=B^2-4*q^k*A) : ∃ t : ℤ, q^k*t^2+B*t+A=0 := by
  have par : (2:ℤ)∣B+S := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast
    have z := congrArg (fun x:ℤ => (x:ZMod 2)) square
    push_cast at z
    have four : (4:ZMod 2)=0 := by decide
    rw [four,zero_mul,zero_mul,sub_zero] at z
    exact (show ∀ x y : ZMod 2, y^2=x^2 → x+y=0 by decide) _ _ z
  obtain ⟨r,hr⟩ := par
  have hs : S=2*r-B := by omega
  rw [hs] at square
  have prod : r*(B-r)=q^k*A := by nlinarith [square]
  have helper (i j : ℤ) (sum : i+j=B) (h : i*j=q^k*A) (div : q^k∣i) :
      ∃ t : ℤ, q^k*t^2+B*t+A=0 := by
    obtain ⟨z,hz⟩ := div
    have nz := pow_ne_zero k prime.ne_zero
    have az : z*j=A := mul_left_cancel₀ nz (by linear_combination h-j*hz)
    refine ⟨-z,?_⟩
    rw [←sum,hz,←az]; ring
  have dv : q^k∣r*(B-r) := ⟨A,prod⟩
  by_cases hrq : q∣r
  · have hj : ¬q∣B-r := fun hd => unit (by simpa using dvd_add hd hrq)
    exact helper r (B-r) (by ring) prod (((prime.coprime_iff_not_dvd.2 hj).pow_left).dvd_of_dvd_mul_right dv)
  · have dr := ((prime.coprime_iff_not_dvd.2 hrq).pow_left (m:=k)).dvd_of_dvd_mul_left dv
    exact helper (B-r) r (by ring) (by simpa [mul_comm] using prod) dr

theorem represents (n a b c u l h t : ℤ) (source : a^3+(-a+9*b)^3+(3*c)^3=27*n)
    (lu : ¬(3:ℤ)∣l) (root : leading u l h*t^2+middle a b c u l h*t+constant a b c u l h=0) :
    IsSumOfThreeCubes n := by
  have eq := congrArg (fun x:ℤ => (x:ZMod 3)) root
  dsimp [leading,middle,constant] at eq
  push_cast at eq
  have z := residue (a:ZMod 3) b c u l h t
  dsimp [leading,middle,constant] at z
  have eq' : (l:ZMod 3)*((a:ZMod 3)+u*t)^2=0 := z ▸ eq
  have nz := (ZMod.intCast_zmod_eq_zero_iff_dvd l 3).not.mpr lu
  have base := (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp eq').resolve_left nz)
  have by3 : (3:ℤ)∣a+t*u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by push_cast; simpa [mul_comm] using base)
  obtain ⟨x,hx⟩ := by3
  refine ⟨x,-x+3*b+t*l,c+t*h,?_⟩
  have e := (polynomial a b c u l h t).1
  rw [root,source,mul_zero,add_zero] at e
  have h2 : -a+9*b+t*(-u+3*l)=3*(-x+3*b+t*l) := by linear_combination -hx
  rw [hx,h2] at e
  nlinarith only [e]

theorem of_prime_direction (n a b c u l h q S : ℤ) (k : ℕ)
    (source : a^3+(-a+9*b)^3+(3*c)^3=27*n) (prime : Prime q) (lu : ¬(3:ℤ)∣l)
    (direction : leading u l h=q^k) (unit : ¬q∣middle a b c u l h)
    (square : S^2=(middle a b c u l h)^2-4*leading u l h*constant a b c u l h) :
    IsSumOfThreeCubes n := by
  rw [direction] at square
  obtain ⟨t,rt⟩ := integer_root q k _ _ S prime unit square
  exact represents n a b c u l h t source lu (direction ▸ rt)

#print axioms polynomial
#print axioms residue
#print axioms integer_root
#print axioms represents
#print axioms of_prime_direction
end ThreeCubesResearch.RamifiedPrimeDirectionSquare
