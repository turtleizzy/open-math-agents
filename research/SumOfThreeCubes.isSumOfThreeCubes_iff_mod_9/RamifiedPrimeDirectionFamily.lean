import RamifiedDirectionGeometry

/-! An infinite family of actual common-target, collinear representations
of exact respective denominators 3, 125 and 1 along the direction
(-7,13,-9), whose cube sum is 9·5³. -/
namespace ThreeCubesResearch.RamifiedPrimeDirectionFamily
open SumOfThreeCubes

def target {R : Type*} [CommRing R] (j : R) :=
  -2256772817812500*j^6+38919195900000*j^5+1304390587500*j^4+6042088000*j^3-41406300*j^2+56160*j+1028
def old {R : Type*} [CommRing R] (j : R) : Fin 3 → R :=
  ![16-421200*j^2,78975*j^2+29,236925*j^2+6240*j-9]
def out {R : Type*} [CommRing R] (j : R) : Fin 3 → R :=
  ![10-263250*j^2,254475*j^2+1,-78975*j^2+2080*j+3]
def other {R : Type*} [CommRing R] (j : R) : Fin 3 → R :=
  ![7060950*j^2+393120*j+3938,-42415425*j^2-730080*j-4867,41514525*j^2+765440*j+3831]
def dir {R : Type*} [CommRing R] : Fin 3 → R := ![-7,13,-9]
def t {R : Type*} [CommRing R] (j : R) := -2+234*(15*j)^2
def b {R : Type*} [CommRing R] (j : R) := 4*(4407*(15*j)^2+2808*(15*j)+413)

theorem points {R : Type*} [CommRing R] (j : R) :
    (old j 0)^3+(old j 1)^3+(old j 2)^3=3^3*target j ∧
    (other j 0)^3+(other j 1)^3+(other j 2)^3=125^3*target j ∧
    (out j 0)^3+(out j 1)^3+(out j 2)^3=target j := by
  refine ⟨?_,?_,?_⟩ <;> dsimp [old,other,out,target] <;> ring

theorem line {R : Type*} [CommRing R] (j : R) (i : Fin 3) :
    3*out j i=old j i+t j*dir i ∧ 3*other j i=125*old j i-(125*t j+b j)*dir i := by
  fin_cases i <;> constructor <;> dsimp [dir,t,b,old,other,out] <;> ring

theorem primitive (j : ℤ) :
    ¬(3:ℤ)∣old j 0 ∧ ¬(5:ℤ)∣other j 0 ∧ ¬(5:ℤ)∣b j := by
  dsimp [old,other,b]
  constructor
  · rintro ⟨k,h⟩; omega
  constructor
  · rintro ⟨k,h⟩; omega
  · rintro ⟨k,h⟩; ring_nf at h; omega

theorem integral (j : ℤ) : IsSumOfThreeCubes (target j) :=
  ⟨out j 0,out j 1,out j 2,(points j).2.2.symm⟩

open Polynomial in
theorem squarefree7 :
    let D := target (X:Polynomial (ZMod 7))
    D= -X^6+3*X^5-3*X^3+2*X^2-X-1 ∧
    (-X^4-3*X^3-X^2+3*X+3)*D+(-X^5+X^4+X^2-X+3)*D.derivative=1 := by
  dsimp only
  have ch : (7:Polynomial (ZMod 7))=0 := CharP.cast_eq_zero _ 7
  have h : target (X:Polynomial (ZMod 7))=-X^6+3*X^5-3*X^3+2*X^2-X-1 := by
    dsimp [target]; linear_combination (-322396116830357*X^6+5559885128571*X^5+186341512500*X^4+863155429*X^3-5915186*X^2+8023*X+147)*ch
  rw [h]
  refine ⟨rfl,?_⟩
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,derivative_neg,derivative_one,
    zero_mul,zero_add,mul_one,map_natCast]
  linear_combination (X^10-3*X^9+X^8+3*X^6-3*X^5+4*X^4+2*X^3-4*X^2+X-1)*ch

#print axioms points
#print axioms line
#print axioms primitive
#print axioms integral
#print axioms squarefree7
end ThreeCubesResearch.RamifiedPrimeDirectionFamily
