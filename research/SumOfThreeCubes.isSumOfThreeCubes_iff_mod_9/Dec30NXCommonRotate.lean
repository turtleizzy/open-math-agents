import Dec30NXCommonCRT

/-! Each angular condition now produces an actual integral pair of the same norm. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {m n h H z : ℤ} {Y R A : Eis}

theorem scalar_mark (a : ℤ) (X : Eis) : mark ((a:Eis)*X)=a*mark X := by
  simp [mark]
  ring

theorem rotate (e : Y=R*A) (u : IsCoprime R.norm m) (t : Aim m Y h R) :
    ∃ X : Eis, h ≡ mark X [ZMOD m] ∧ X.norm=Y.norm := by
  let X := star R*A
  have i : Y*star R^2=(R.norm:Eis)*X := by
    have l : (R.norm:Eis)=R*star R := by simpa using algebraMap_norm_eq_mul_star R
    rw [e,l]
    unfold X
    ring
  unfold Aim at t
  rw [i,scalar_mark,mul_comm h] at t
  exact ⟨X,cancel u t,by rw [e,map_mul,map_mul,QuadraticAlgebra.norm_star]⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Simultaneous (n σ m : ℤ) (h goal : ι → ℤ) : Prop :=
  ∀ L : ℤ, ∃ z : ℤ, L < |z| ∧
    (∃ Y : Eis, σ ≡ mark Y [ZMOD m] ∧ z^3+σ*Y.norm=n) ∧
    ∀ i, ∃ X : Eis, goal i ≡ mark X [ZMOD m] ∧ z^3+h i*X.norm=n

theorem finish {goal : ι → ℤ} (U V : ι → Eis) (W : Eis)
    (u : ∀ i, IsCoprime (V i).norm m)
    (b : ∀ i, Aim m (others U i*(whole V*W)) (goal i) (V i))
    (h : z^3+(whole U*(whole V*W)).norm=n) :
    ∀ i, ∃ X : Eis, goal i ≡ mark X [ZMOD m] ∧ z^3+(U i).norm*X.norm=n := by
  intro i
  have d : others U i*(whole V*W)=V i*(others U i*others V i*W) := by
    rw [←unpack V i]
    ring
  obtain ⟨X,f,q⟩ := rotate d (u i) (b i)
  refine ⟨X,f,?_⟩
  rw [q,←map_mul,←mul_assoc,unpack,h]

#print axioms rotate
#print axioms finish

end Common

end ThreeCubesResearch.NX
