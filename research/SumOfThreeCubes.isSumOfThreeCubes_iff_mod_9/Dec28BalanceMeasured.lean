import Dec28BalanceTop

/-! The ratios of the base, cofactor and both coordinates on each progression. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra
open Dickson (Lead)

def Scale (n C D m : ℤ) := A n C D ^ 2*D^3*m
def Gain (a C : ℤ) := 27*a^6*C^3

variable {a b n C D : ℤ} {Y d : ℕ → ℤ} {T : Eis} {V : ℕ → Eis} {U : Vec ℤ}

structure Size (k g C D : ℤ) (T : Eis) (Y d : ℕ → ℤ) (X : ℕ → Eis) : Prop where
  base : Lead 6 (fun i => k*Y i) (g*(D^2*T.norm*C))
  div : Lead 6 (fun i => k*d i) (g*C^3)
  pair : Top 6 (fun i => (k:Eis)*X i) ((↑(g*(D^3*T.norm) : ℤ):Eis)*T)

theorem measured (h : ∀ i : ℕ, Row n C D (a*i+b) (Y i) (d i) T (V i) U) :
    Size (Scale n C D T.norm) (Gain a C) C D T Y d (fun i => T*V i) := by
  constructor
  · have e := (lead_Y n C D (Lead.linear a b)).scale (D^2*T.norm)
    rw [show (fun i => Scale n C D T.norm*Y i) =
        fun i : ℕ => D^2*T.norm*(C*A n C D^2+3*(a*i+b)^2*B n C D (a*i+b)^2) by
      funext i;rw [(h i).base];unfold Scale;ring,
      show Gain a C*(D^2*T.norm*C)=D^2*T.norm*(27*a^6*C^4) by unfold Gain;ring]
    exact e
  · rw [show (fun i => Scale n C D T.norm*d i) =
        fun i : ℕ => N n (G n C D (a*i+b)) by
      funext i;rw [(h i).factor];unfold Scale;ring,
      show Gain a C*C^3=27*a^6*C^6 by unfold Gain;ring]
    exact lead_G n C D (Lead.linear a b)
  let c : Eis := (D:Eis)^3*(T.norm:Eis)*T
  have e := (lead_psi n C D U (Lead.linear a b)).scale c
  rw [show (fun i => (Scale n C D T.norm:Eis)*(T*V i)) =
        fun i : ℕ => c*psi n C D (a*i+b) U by
    funext i;rw [(h i).pair];unfold Scale c;push_cast;ring,
    show (↑(Gain a C*(D^3*T.norm):ℤ):Eis)*T=c*↑(27*a^6*C^3:ℤ) by
      unfold Gain c;push_cast;ring]
  exact e

#print axioms measured

end ThreeCubesResearch.CubicBalance
