import Dec30NXSyncExtract

/-! The signed coefficients avoid the prescribed primes and have cube support. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B D H s σ x y : ℤ} {R : Eis}

theorem coefficient (w : σ=1 ∨ σ= -1) (p : Matches n σ m B D H ⟨x,y⟩ R) :
    let h := σ*R.norm
    h ≡ x+y [ZMOD m] ∧ h ≡ σ [ZMOD B^25] ∧ |H|<σ*h ∧ IsCoprime h (B*m*D) ∧
    (∃ u v : ℤ, σ*h=u^2-u*v+v^2) ∧ ∀ p : ℕ, p.Prime → (p:ℤ)∣h → ∃ a : ZMod p, a^3=n := by
  obtain ⟨r,g,l,f,j,b⟩ := p
  have i : (1:ℤ) ≡ R.norm [ZMOD B^25] := by simpa using r.norm
  have c := cop_transfer (i.of_dvd (dvd_pow_self _ (by decide))) isCoprime_one_left
  have k := (c.mul_right l).mul_right f
  have e : σ*(σ*R.norm)=R.norm := by rcases w with rfl|rfl <;> ring
  dsimp only
  refine ⟨g,by simpa using i.symm.mul_left σ,by rw [e];exact j,?_,
    ⟨R.re,R.im,by rw [e,norm_formula]⟩,?_⟩
  · rcases w with rfl|rfl
    · simpa using k
    simpa using k.neg_left
  intro p hp d
  exact b p hp (by rw [←e];exact dvd_mul_of_dvd_right d _)

theorem independent {a b : ℤ} (w : σ=1 ∨ σ= -1) (p : IsCoprime a b) :
    IsCoprime (σ*a) (σ*b) := by
  rcases w with rfl|rfl
  · simpa using p
  simpa using p.neg_left.neg_right

#print axioms coefficient
#print axioms independent

end Sync

end ThreeCubesResearch.NX
