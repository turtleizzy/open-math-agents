import Dec30NXSyncRows

/-! Every local pair has an approximant at the same unbounded sequence of values of the cube variable. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B D H s σ : ℤ}

theorem extract (g : Prescribe n σ) (w : σ=1 ∨ σ= -1)
    (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m) (d : D≠0)
    (H s : ℤ) (q : IsCoprime (n-s^3) m) :
    ∃ R : ℤ → ℤ → Eis, (∀ x y, x^3+y^3+s^3 ≡ n [ZMOD m] → Matches n σ m B D H ⟨x,y⟩ (R x y)) ∧
    (∀ x y u v, x^3+y^3+s^3 ≡ n [ZMOD m] → u^3+v^3+s^3 ≡ n [ZMOD m] →
      ¬(x ≡ u [ZMOD m] ∧ y ≡ v [ZMOD m]) → IsCoprime (R x y).norm (R u v).norm) ∧
    ∀ L : ℤ, ∃ z : ℤ, ∃ Y : Eis, L < |z| ∧ s ≡ z [ZMOD m] ∧
      σ ≡ mark Y [ZMOD B] ∧ z^3+σ*Y.norm=n ∧
      ∀ x y, x^3+y^3+s^3 ≡ n [ZMOD m] →
        ∃ A : Eis, R x y*A=Y ∧ EqE m ⟨x,y⟩ A ∧ σ*(R x y).norm ≡ mark A [ZMOD B*m] ∧
          z^3+σ*(R x y).norm*A.norm=n := by
  classical
  obtain ⟨T,o⟩ := uniform g w hb hb3 hm c d H s q
  obtain ⟨P,p,l,z⟩ := o (Rows n m s) (fun i => point i.val) (fun i => i.property)
  let R : ℤ → ℤ → Eis := fun x y =>
    if h : x^3+y^3+s^3 ≡ n [ZMOD m] then P (index hm h) else 1
  have e (x y : ℤ) (h : x^3+y^3+s^3 ≡ n [ZMOD m]) : R x y=P (index hm h) := dif_pos h
  refine ⟨R,?_,?_,?_⟩
  · intro x y h
    rw [e x y h]
    obtain ⟨a,b,j,t,v,r⟩ := p (index hm h)
    exact ⟨a,b.trans (index_eq hm h).mark'.symm,j,t,v,r⟩
  · intro x y u v h i a
    rw [e x y h,e u v i]
    exact l (index_ne hm h i a)
  intro L
  obtain ⟨Z,Y,b,a,_,i,f,t⟩ := z L
  refine ⟨Z,Y,b,a,i,f,?_⟩
  intro x y h
  rw [e x y h]
  obtain ⟨A,r,v,j,k⟩ := t (index hm h)
  exact ⟨A,r,(index_eq hm h).trans v,j,k⟩

#print axioms extract

end Sync

end ThreeCubesResearch.NX
