import Dec30QCSolidDet
import Dec30QCSolidShift

/-! A bounded representative of each lattice class can be chosen with nonzero collision determinant. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

structure Box (k : ℤ) (R : Vec Eis) : Prop where
  r₁ : 0 < R.r.re ∧ R.r.re ≤ k
  r₂ : |R.r.im| ≤ 6*k
  s₁ : 0 < R.s.re ∧ R.s.re ≤ k
  s₂ : 0 < R.s.im ∧ R.s.im ≤ k
  t₁ : 0 < R.t.re ∧ R.t.re ≤ k
  t₂ : 0 < R.t.im ∧ R.t.im ≤ k

variable {k n : ℤ}

theorem interval (hk : 0 < k) (x : ℤ) :
    ∃ i, 0 < x+k*i ∧ x+k*i ≤ k := by
  have e := Int.emod_add_mul_ediv (x-1) k
  have a := Int.emod_nonneg (x-1) hk.ne'
  have b := Int.emod_lt_of_pos (x-1) hk
  exact ⟨-((x-1)/k),by rw [mul_neg]; omega,by rw [mul_neg]; omega⟩

theorem square_box (hk : 0 < k) (a : Eis) :
    ∃ i : Eis, let s := a+(k:Eis)*i
               (0 < s.re ∧ s.re ≤ k) ∧ (0 < s.im ∧ s.im ≤ k) := by
  obtain ⟨u,hu⟩ := interval hk a.re
  obtain ⟨v,hv⟩ := interval hk a.im
  exact ⟨⟨u,v⟩,by simpa using And.intro hu hv⟩

theorem reserve (hn : ¬∃ i : ℤ, i^3=n) (hk : 0 < k) (R : Vec Eis) :
    ∃ V : Vec Eis, let S := shift R k V
                   Box k S ∧ (form n S).det ≠ 0 := by
  obtain ⟨a,h₁,h₂⟩ := square_box hk R.r
  obtain ⟨s,h₃,h₄⟩ := square_box hk R.s
  obtain ⟨t,h₅,h₆⟩ := square_box hk R.t
  let S := shift R k ⟨a,s,t⟩
  obtain ⟨i,hi,hr⟩ := Form.step (S.r-6*(k:Eis)*W) (form n S).v (form n S).w hk
  let V : Vec Eis := ⟨a+((i:Eis)-6)*W,s,t⟩
  have e : (shift R k V).r=S.r-6*(k:Eis)*W+(i:Eis)*((k:Eis)*W) := by
    simp only [shift,V,S]
    ring
  have e₁ : (shift R k V).r.re=S.r.re := by rw [e]; simp [W]
  have e₂ : (shift R k V).r.im=S.r.im-6*k+(i:ℤ)*k := by rw [e]; simp [W]
  have b : Box k (shift R k V) := by
    refine ⟨e₁.symm ▸ h₁,?_,h₃,h₄,h₅,h₆⟩
    rw [e₂,abs_le]
    change 0 < S.r.im ∧ S.r.im ≤ k at h₂
    have ll := mul_nonneg (Int.natCast_nonneg i) hk.le
    have ul := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ 11 by omega) hk.le
    omega
  refine ⟨V,b,Form.nonzero hn ?_ ?_⟩
  · intro r
    have a := b.s₁.1
    rw [r,re_zero] at a
    omega
  · change (Form.mk (shift R k V).r (form n S).v (form n S).w).res ≠ 0
    rw [e]; exact hr

#print axioms reserve

end Flag.Solid

end ThreeCubesResearch.QC
