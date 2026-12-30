import Dec30NXSyncCoefficient

/-! A common unbounded sequence of cube roots lifting every local pair at once. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

theorem criterion (n : ℤ) (nz : n≠0) :
    (n%9≠4 ∧ n%9≠5) ↔
    ∃ σ : ℤ, (σ=1 ∨ σ= -1) ∧
    ∀ B m D H s : ℤ, B≠0 → 3*n∣B → m≠0 → IsCoprime B m → D≠0 → IsCoprime (n-s^3) m →
    ∃ h : ℤ → ℤ → ℤ,
    (∀ x y : ℤ, x^3+y^3+s^3 ≡ n [ZMOD m] →
      h x y ≡ x+y [ZMOD m] ∧ h x y ≡ σ [ZMOD B^25] ∧ |H|<σ*h x y ∧ IsCoprime (h x y) (B*m*D) ∧
      (∃ u v : ℤ, σ*h x y=u^2-u*v+v^2) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣h x y → ∃ a : ZMod p, a^3=n) ∧
    (∀ x y u v : ℤ, x^3+y^3+s^3 ≡ n [ZMOD m] → u^3+v^3+s^3 ≡ n [ZMOD m] →
      ¬(x ≡ u [ZMOD m] ∧ y ≡ v [ZMOD m]) → IsCoprime (h x y) (h u v)) ∧
    ∀ L : ℤ, ∃ z : ℤ, L < |z| ∧ s ≡ z [ZMOD m] ∧
      (∃ a b : ℤ, σ ≡ a+b [ZMOD B] ∧ z^3+σ*(a^2-a*b+b^2)=n) ∧
      ∀ x y : ℤ, x^3+y^3+s^3 ≡ n [ZMOD m] →
        ∃ a b : ℤ, x ≡ a [ZMOD m] ∧ y ≡ b [ZMOD m] ∧ h x y ≡ a+b [ZMOD B*m] ∧
          z^3+h x y*(a^2-a*b+b^2)=n := by
  constructor
  · intro ad
    obtain ⟨σ,w,g⟩ := signed ad
    refine ⟨σ,w,?_⟩
    intro B m D H s hb hb3 hm c d q
    obtain ⟨R,a,b,l⟩ := extract g w hb hb3 hm c d H s q
    refine ⟨fun x y => σ*(R x y).norm,fun x y p => coefficient w (a x y p),
      fun x y u v p i t => independent w (b x y u v p i t),?_⟩
    intro L
    obtain ⟨z,Y,r,f,t,e,k⟩ := l L
    refine ⟨z,r,f,⟨Y.re,Y.im,t,by rw [←norm_formula,e]⟩,?_⟩
    intro x y j
    obtain ⟨A,_,i,p,u⟩ := k x y j
    exact ⟨A.re,A.im,i.re,i.im,p,by rw [←norm_formula,u]⟩
  rintro ⟨σ,_,g⟩
  obtain ⟨_,_,_,l⟩ := g (9*n) 1 1 0 0 (mul_ne_zero (by decide) nz)
    ⟨3,by ring⟩ one_ne_zero isCoprime_one_right one_ne_zero isCoprime_one_right
  obtain ⟨z,_,_,⟨x,y,p,e⟩,_⟩ := l 0
  exact residue_obstruction (p.of_dvd (dvd_mul_right _ _)) e

#check criterion
#print axioms criterion

end Sync

end ThreeCubesResearch.NX
