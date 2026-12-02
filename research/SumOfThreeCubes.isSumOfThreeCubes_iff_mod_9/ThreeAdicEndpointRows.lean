import UniformFirstPath

/-! Reference endpoints for the nonzero residue classes of admissible
targets outside 9ℤ, including all 3-powers removed from the *raw* coordinates. -/
namespace ThreeCubesResearch.ThreeAdicEndpointRows
open CubicPath UniformFirstPath UniformFiberBezout

def row : Fin 15 → Fin 14 := ![0,1,1,2,2,3,4,5,6,7,8,9,10,11,12]
def rep : Fin 15 → ℤ := ![1,1,1,2,2,2,3,3,3,6,6,6,12,12,12]
def base : Fin 15 → ℤ := ![1,1,4,1,-2,-2,1,1,1,1,1,1,1,1,1]
def nu : Fin 15 → ℕ := ![7,7,7,8,8,8,28,197,1380,90,116,116,25,176,1233]
def weight : Fin 15 → ℕ := ![0,1,1,0,0,0,0,0,0,0,0,0,0,0,0]
def exponent : Fin 15 → ℕ := ![0,0,0,0,0,0,24,168,1176,96,96,96,12,84,588]
def factor : Fin 15 → ℕ := ![3,3,1,1,1,1,3,3,3,3,3,3,3,3,3]
def value : Fin 15 → ℤ := ![2,1,4,1,2,4,4,1,2,4,2,1,4,2,1]
def direction : Fin 15 → Point ℤ :=
  ![![16,22,22,0],![5,17,17,0],![22,9,22,0],![0,0,1,0],![0,0,8,0],![0,0,4,0],
    ![5,20,20,0],![14,20,20,0],![22,25,25,0],![25,4,4,0],![26,20,20,0],
    ![10,7,7,0],![2,20,20,0],![1,19,19,0],![5,5,5,0]]

def pairSum (j : Fin 14) (p : Point ℤ) : ℤ :=
  if omitZero j then p 1+p 2 else p 0+p 2

def raw (l : Fin 15) := actual (rep l) (row l) (base l)
def point (l : Fin 15) : Point ℤ := fun i => raw l i/3^nu l
def sunit (l : Fin 15) : ℤ := pairSum (row l) (point l)/3^weight l
def eunit (l : Fin 15) : ℤ := initialScale (row l)/3^exponent l

def dot (p u : Point ℤ) : ℤ := p 0^2*u 0+p 1^2*u 1+p 2^2*u 2
def cubic (u : Point ℤ) : ℤ := u 0^3+u 1^3+u 2^3

def Good (l : Fin 15) : Prop :=
  (∀ i, raw l i=3^nu l*point l i) ∧
  pairSum (row l) (point l)=3^weight l*sunit l ∧
  initialScale (row l)=3^exponent l*eunit l ∧
  ¬3∣sunit l ∧ ¬3∣eunit l ∧ ¬3∣point l 3 ∧
  (∃ i : Fin 3, ¬3∣point l i.castSucc) ∧
  (factor l=1 ∨ factor l=3) ∧ (base l≠0) ∧ nu l+weight l+3≤1390 ∧
  (factor l=3 ↔ ∀ i : Fin 3, ¬3∣point l i.castSucc) ∧
  direction l 3=0 ∧ 27∣dot (point l) (direction l) ∧
  (sunit l*point l 3*cubic (direction l))≡
    (factor l:ℤ)*eunit l^2*value l [ZMOD ((factor l:ℤ)*9)]

instance (l : Fin 15) : Decidable (Good l) := by unfold Good; infer_instance

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem good : ∀ l : Fin 15, Good l := by decide +kernel

theorem cover : ∀ r : Fin 5, ∀ h t : ZMod 9,
    h≠0 → h≠3 → h≠6 → t≠0 → t≠3 → t≠6 →
    ∃ l : Fin 15, rep l=(![1,2,3,6,12] : Fin 5 → ℤ) r ∧
      (t=h*(value l:ZMod 9) ∨ t= -(h*(value l:ZMod 9))) := by decide +kernel

#print axioms good
#print axioms cover
end ThreeCubesResearch.ThreeAdicEndpointRows
