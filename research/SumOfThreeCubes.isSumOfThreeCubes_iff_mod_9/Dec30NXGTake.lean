import Dec30NXGStep

/-! At most eight Pell steps arrange the simultaneous unit residues. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Rotation

structure State (t f g : ℤ) (k : ℕ) : Prop where
  form : Form t f g=w t
  one : 9 ∣ f-1
  step : 9 ∣ g-(t-(k:ℤ)*b t)
  link : w t ∣ 9*g-f
  last : w t ∣ f-((3:ℤ)^k)^3

variable {t f g : ℤ} {k : ℕ}

theorem initial (t : ℤ) : State t 1 t 0 := by
  exact ⟨seed t,by simp,by simp,⟨1,by unfold w;ring⟩,by simp⟩

theorem State.move (p : State t f g k) : State t (X t f g) (Y t f g) (k+1) := by
  obtain ⟨i,⟨u,hu⟩⟩ := shift (t:=t) p.one g
  obtain ⟨j,⟨v,hv⟩⟩ := at_w p.link
  obtain ⟨l,hl⟩ := p.step
  obtain ⟨r,hr⟩ := p.last
  refine ⟨by rw [preserve,p.form],i,⟨l+u,?_⟩,j,⟨v+27*r,?_⟩⟩
  · push_cast
    linear_combination hu+hl
  rw [pow_succ]
  linear_combination hv+27*hr

theorem iterate (t : ℤ) (k : ℕ) : ∃ f g : ℤ, State t f g k := by
  induction k with
  | zero => exact ⟨1,t,initial t⟩
  | succ k ih =>
    obtain ⟨f,g,p⟩ := ih
    exact ⟨_,_,p.move⟩

theorem nine (t : ℤ) : ∃ k : ℕ, k<9 ∧ ∃ f g : ℤ, State t f g k ∧ 9 ∣ g-1 := by
  let j := -(t-1)*(3*Q t+1)
  let k := (j%9).toNat
  have q : k<9 := by unfold k;omega
  have l : 9 ∣ (k:ℤ)-j := by unfold k;omega
  obtain ⟨f,g,p⟩ := iterate t k
  obtain ⟨u,hu⟩ := p.step
  obtain ⟨v,hv⟩ := l
  have e : (t-1)-j*b t=9*(t-1)*Q t^2 := by unfold b j;ring
  exact ⟨k,q,f,g,p,u-v*b t+(t-1)*Q t^2,by linear_combination hu-b t*hv+e⟩

#print axioms State.move
#print axioms nine
end Toric.Rotation

end ThreeCubesResearch.NX
