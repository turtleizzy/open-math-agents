import RamifiedCyclicQuadraticTrace

/-! Two independent conjugate prime-direction pairs and their skew double trace. -/
namespace ThreeCubesResearch.RamifiedBiquadraticTrace
open CubicPath RamifiedCyclicQuadraticTrace

abbrev K1 := QuadraticAlgebra ℤ 62784 0
abbrev K := QuadraticAlgebra K1 98613 0

def inFirst (a b : ℤ) : K := ⟨⟨a,b⟩,0⟩
def inSecond (a b : ℤ) : K := ⟨⟨a,0⟩,⟨b,0⟩⟩
def conj1 (x : K) : K := ⟨star x.re,star x.im⟩
def conj12 (x : K) : K := conj1 (star x)

def A : Point K := ![inFirst 1158 (-5),inFirst 2004 (-7),inFirst (-1806) 9,inFirst 174 0]
def C : Point K := ![inSecond (-636) 2,inSecond (-2994) 10,inSecond 3327 (-9),inSecond 186 0]

def M : Point K := chord 20 A (cycle C)
def U : Point K := chord 20 M (fun i => conj12 (M i))
def output : Point K := chord 20 U (fun i => conj1 (U i))

def solution : Point ℤ := ![-11519299129249290448785962083724916823694818960150493474822269427191797,-23860089950979515470595317458675319285928674964145927671297593631839435,24427998963807036032653982768808812161566049316129607742823895160159172,-2991339978049409617790751718779955934010580425219363937345299018587800]
def rawScale : ℤ := 848009699329802519735042140193539465251510284478457880569680589353582607932783308735107450974599121059001823476873953280

theorem directional_data : (-5:ℤ)^3+(-7)^3+9^3=9*29 ∧
    (2:ℤ)^3+10^3+(-9)^3=9*31 ∧ 62784=24^2*(109:ℤ) ∧
    98613=3^2*(10957:ℤ) ∧ Nat.Prime 109 ∧ Nat.Prime 10957 := by norm_num

theorem inputs_on : On 20 A ∧ On 20 C := by unfold On; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem evaluated (i : Fin 4) : output i = ⟨0,⟨0,rawScale*solution i⟩⟩ := by
  fin_cases i <;> decide +kernel

theorem exact : On 20 solution ∧ IsCoprime (solution 3) (3*29*31) ∧
    Int.gcd (Int.gcd (solution 0) (solution 1)) (Int.gcd (solution 2) (solution 3))=1 := by
  refine ⟨by unfold On; decide +kernel,?_,by decide +kernel⟩
  exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)

theorem precision : rawScale % 3^71=3^70 ∨ rawScale % 3^71=2*3^70 := by decide +kernel

def discriminant (u v w:ℤ) := 9*(101*u^2+800*v^2+300*w^2)^2-
  12*(101^2*u+800^2*v+300^2*w)*(u^3+v^3+w^3)

theorem positive_directions :
    discriminant (-5) (-7) 9=50887893285 ∧ discriminant 2 10 (-9)=79882722648 := by
  decide +kernel

theorem target_polynomial (j : ℤ) :
    (1+101*j)^3+(8+800*j)^3+(3+300*j)^3=(1+101*j)^3+539*(1+100*j)^3 := by ring

#print axioms precision
#print axioms positive_directions
#print axioms target_polynomial
#print axioms directional_data
#print axioms inputs_on
#print axioms evaluated
#print axioms exact
end ThreeCubesResearch.RamifiedBiquadraticTrace
