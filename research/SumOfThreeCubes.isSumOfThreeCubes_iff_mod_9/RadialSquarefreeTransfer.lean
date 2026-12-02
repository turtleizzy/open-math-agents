module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.RadialSquarefreeTransfer

/-- Both primitive representations on the fixed ratio r=1/7. -/
public theorem transfer (S W z : ℤ) (h : 3*(S^3+4*z^3)=5*S*W^2) :
    let A := (S+W)^3+(S-W)^3+(2*z)^3
    3*A=28*S*W^2 ∧
    (7*S+981*W)^3+(7*S-981*W)^3+(14*z)^3=163^3*A := by
  dsimp
  constructor
  · linear_combination 2*h
  · linear_combination -2886936*h

/-- Coprimality at both poles, including nonidentity boundary at 163. -/
public theorem pole_classes (S W : ℤ) (he : 2∣S) (ho : ¬2∣W) (hu : ¬163∣S) :
    ¬2∣S+W ∧ ¬2∣7*S+981*W ∧ ¬163∣(7*S+981*W)+(7*S-981*W) := by
  exact ⟨by omega,by omega,by omega⟩

public theorem mordell_model (S W z : ℚ) (h : 3*(S^3+4*z^3)=5*S*W^2) :
    (300*W)^2*S=(60*z)^3+54000*S^3 := by linear_combination -18000*h

public theorem seed :
    ((-225:ℚ)^2=(-15)^3+54000) ∧
    (3*(-15:ℚ)^2/(2*(-225)))^2-2*(-15)=129/4 ∧
    (1:ℤ)^3+7^3+(-2)^3=2^3*42 ∧
    (-2915:ℤ)^3+2971^3+(-14)^3=(2*163)^3*42 ∧
    Nat.Prime 163 ∧ Nat.gcd 326 2915=1 := by
  norm_num

public theorem scale_values :
    let r : ℚ := 1/7
    3*r^2/(1+3*r-r^3)=7/163 ∧
    (2*r+1)*(r^3+6*r+2)/(3*r*(1+3*r-r^3))=981/163 := by
  norm_num

/-- A second fixed ratio supports both a genuine half and a genuine
third. Their composition reaches an integral point. -/
public theorem complete_scales :
    let r : ℚ := -1/4
    let U := (1-r)/(1+2*r)
    let V := (r^2+4*r+1)/((r-1)*(2*r+1))
    let t := 1-(1-r)*U*V^2
    U=5/2 ∧ V= -1/10 ∧ t=31/32 ∧
    U*(3*t^2/(1+3*t-t^3))=230640/98209 ∧
    V*((2*t+1)*(t^3+6*t+2)/(3*t*(1+3*t-t^3)))= -13432177/45667185 := by
  norm_num

public theorem complete_source (S W z : ℤ) (h : 5*(S^3+4*z^3)=S*W^2) :
    5*((S+W)^3+(S-W)^3+(2*z)^3)=32*S*W^2 ∧
    (20*W)^2*S=(20*z)^3+2000*S^3 := by
  constructor
  · linear_combination 2*h
  · linear_combination -400*h

public theorem complete_seed :
    (-2:ℤ)^3+3^3+1^3=20 ∧
    (3:ℤ)^3+2^3+5^3=2^3*20 ∧
    (34881697:ℤ)^3+8017343^3+42899040^3=18266874^3*20 ∧
    18266874=2*3*17*31*53*(109:ℕ) ∧
    Nat.gcd 34881697 18266874=1 ∧
    Nat.gcd (34881697+8017343) 109=1 ∧
    (let a : ℚ := 3*20^2/(2*(-100))
     let x := a^2-2*20
     let y := a*(20-x)+100
     ((y+100)/(x-20))^2-20-x= -95/9) := by
  norm_num

end ThreeCubesResearch.RadialSquarefreeTransfer
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.transfer
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.pole_classes
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.mordell_model
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.seed
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.scale_values
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.complete_scales
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.complete_source
#print axioms ThreeCubesResearch.RadialSquarefreeTransfer.complete_seed
