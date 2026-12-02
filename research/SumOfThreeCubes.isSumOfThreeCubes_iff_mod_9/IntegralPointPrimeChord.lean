import PrimitiveLinePrimeDirection
import CubicPath

/-! The precise denominator of the third point from an integral endpoint.
This formula uses the primitive lattice of the line and all common content. -/
namespace ThreeCubesResearch.IntegralPointPrimeChord
open CubeDescentFamily CubicPath

def pack (P : Vector) (d : ℤ) : Point ℤ := ![P 0,P 1,P 2,d]
def index (d : ℤ) (P R : Vector) := d*polar R P-polar P R
def second (n d : ℤ) (P R : Vector) := polar R P-d*n
def numerator (n d : ℤ) (P R : Vector) : Vector :=
  fun i => index d P R*R i+second n d P R*(P i-d*R i)

theorem chord_eq (n d : ℤ) (P R : Vector) :
    chord n (pack P d) (pack R 1)=pack (numerator n d P R) (index d P R) := by
  funext i
  fin_cases i <;> dsimp [chord,mix,pack,numerator,index,second,polar] <;> ring

theorem on_level {n d : ℤ} {P R : Vector} (old : total P=n*d^3) (int : total R=n) :
    total (numerator n d P R)=n*(index d P R)^3 := by
  have eq := chord_on (show On n (pack P d) from old)
    (show On n (pack R 1) by simpa [On,pack,total] using int)
  rw [chord_eq] at eq
  exact eq

theorem clear_iff {n d h k : ℤ} {P R U : Vector} (prim : PrimitiveDirection U)
    (line : ∀i,P i-d*R i=h*U i) :
    (∀i,index d P R∣k*numerator n d P R i) ↔ index d P R∣k*h*second n d P R := by
  let z := index d P R
  let v := k*h*second n d P R
  have test (i : Fin 3) : z∣k*numerator n d P R i ↔ z∣v*U i := by
    have ee : k*numerator n d P R i=z*(k*R i)+v*U i := by dsimp [numerator,z,v];rw [line];ring
    rw [ee]
    exact dvd_add_right (dvd_mul_right z (k*R i))
  constructor
  · intro all
    obtain ⟨a,b,c,bez⟩ := prim
    have zz := dvd_add (dvd_add (dvd_mul_of_dvd_right ((test 0).mp (all 0)) a)
      (dvd_mul_of_dvd_right ((test 1).mp (all 1)) b)) (dvd_mul_of_dvd_right ((test 2).mp (all 2)) c)
    change z∣v
    have val : a*(v*U 0)+b*(v*U 1)+c*(v*U 2)=v := by linear_combination v*bez
    rwa [val] at zz
  · intro dz i
    exact (test i).mpr (dvd_mul_of_dvd_left dz _)

theorem reduced_denom {a b k : ℤ} (an : a≠0) :
    a∣k*b ↔ (a/(a.gcd b:ℤ))∣k := by
  let g : ℤ := a.gcd b
  let u := a/g
  let v := b/g
  have au : u*g=a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have bv : v*g=b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have cop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left an)
  have gn : g≠0 := by rintro hz;rw [hz,mul_zero] at au;exact an au.symm
  constructor
  · rintro ⟨t,eq⟩
    apply cop.dvd_of_dvd_mul_right
    refine ⟨t,mul_right_cancel₀ gn ?_⟩
    rw [←au,←bv] at eq
    linear_combination eq
  · rintro ⟨t,rfl⟩
    refine ⟨t*v,?_⟩
    change u*t*b=a*(t*v)
    rw [←au,←bv]
    ring

theorem exact {n d h k : ℤ} {P R U : Vector} (prim : PrimitiveDirection U)
    (line : ∀i,P i-d*R i=h*U i) (finite : index d P R≠0) :
    (∀i,index d P R∣k*numerator n d P R i) ↔
      index d P R/((index d P R).gcd (h*second n d P R):ℤ)∣k := by
  rw [clear_iff prim line,mul_assoc]
  exact reduced_denom finite

#print axioms on_level
#print axioms exact
end ThreeCubesResearch.IntegralPointPrimeChord
