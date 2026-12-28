import Dec28BalanceLead

/-! Coordinate growth under Eisenstein arithmetic. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra
open Dickson (Lead)

def Top (k : ℕ) (f : ℕ → Eis) (a : Eis) :=
  Lead k (fun i => (f i).re) a.re ∧ Lead k (fun i => (f i).im) a.im

namespace Top

variable {k j : ℕ} {f g : ℕ → Eis} {a b : Eis}

theorem add (hf : Top k f a) (hg : Top k g b) :
    Top k (fun i => f i + g i) (a+b) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem sub (hf : Top k f a) (hg : Top k g b) :
    Top k (fun i => f i - g i) (a-b) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem mul (hf : Top k f a) (hg : Top j g b) :
    Top (k+j) (fun i => f i * g i) (a*b) := by
  constructor
  · exact (hf.1.mul hg.1).add ((hf.2.scale (-1)).mul hg.2)
  exact ((hf.1.mul hg.2).add (hf.2.mul hg.1)).add ((hf.2.scale (-1)).mul hg.2)

theorem scale (c : Eis) (hf : Top k f a) :
    Top k (fun i => c*f i) (c*a) := by
  have u : Top 0 (fun _ => c) c := ⟨Lead.const _,Lead.const _⟩
  simpa using u.mul hf

theorem cube (hf : Top 2 f a) : Top 6 (fun i => (f i)^3) (a^3) := by
  simp only [pow_succ,pow_zero,one_mul]
  exact (hf.mul hf).mul hf

end Top

#print axioms Top.mul

end ThreeCubesResearch.CubicBalance
