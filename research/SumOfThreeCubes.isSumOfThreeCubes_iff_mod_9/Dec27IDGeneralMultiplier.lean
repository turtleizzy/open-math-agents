import Dec27IDGeneralSeed

/-! The multiplier and its divisibility at the prescribed denominator. -/
namespace ThreeCubesResearch.ID.Translate

variable {c a G B D r v K J s : ℤ}

theorem Seed.ground (f : Seed c a G B D r v K J s) :
    IsCoprime G (4*a) := by
  exact ⟨1,-32*a,by linear_combination f.level⟩

theorem Seed.levelK (f : Seed c a G B D r v K J s) : IsCoprime G K := by
  have h₂ : IsCoprime G 2 :=
    f.ground.of_isCoprime_of_dvd_right ⟨2*a,by ring⟩
  have hc : IsCoprime G (2*(14*a-1)*B^3) :=
    (h₂.mul_right f.factor).mul_right f.baseG.pow_right
  apply (hc.add_mul_left_right (2*B^2+B*D-D^2-D^3)).of_isCoprime_of_dvd_right
  exact ⟨4*a,by linear_combination -f.toFrame.combo⟩

theorem Seed.baseK (f : Seed c a G B D r v K J s) : IsCoprime B K := by
  have h₂ : IsCoprime B 2 :=
    f.baseC.symm.of_isCoprime_of_dvd_right (dvd_mul_right ..)
  have hG : IsCoprime B (G+1) := by rw [f.half];exact h₂.mul_right f.baseJ.symm
  have hv : IsCoprime B v := f.baseD.of_isCoprime_of_dvd_right ⟨8*a,by rw [f.root,mul_comm v]⟩
  have hc : IsCoprime B (-(2*v*(G+1)*D^2)) :=
    (((h₂.mul_right hv).mul_right hG).mul_right f.baseD.pow_right).neg_right
  have he : K= -(2*v*(G+1)*D^2)+B*(7*B^2+6*v*B) := by rw [f.mult];ring
  rw [he]
  exact hc.add_mul_left_right _

theorem Seed.thirdK (f : Seed c a G B D r v K J s) : IsCoprime 3 K := by
  have hh := f.level_residue.2
  exact f.levelK.of_isCoprime_of_dvd_left (by omega)

theorem Seed.shift (f : Seed c a G B D r v K J s) :
    ∃ h : ℤ, K-2*c*h=27*B^3 := by
  obtain ⟨l,hl⟩ := f.atC
  let i := 4*c^2*(16*a-v)
  let j := 4*c^2*(2-s^2)
  let m := 4*c^2*v
  have hB : B=1+2*c*i := f.toFrame.pair
  have hV : v= -s+c*j := by unfold j;rw [f.offset,f.cube];ring
  have hD : D=2*c*m := by unfold m;rw [f.root,f.cube];ring
  refine ⟨-l-20*i*(B^2+B+1)+6*v*i*(B+1)+3*j-2*v*(G+1)*m*D,?_⟩
  linear_combination f.mult - 2*hl + (-20*(B^2+B+1)+6*v*(B+1))*hB
    + 6*hV - 2*v*(G+1)*D*hD

theorem Seed.reduced (f : Seed c a G B D r v K J s) : IsCoprime (2*c) K := by
  have hc := f.c3
  obtain ⟨z,hz⟩ : 3∣c-1 := by omega
  have h₃ : IsCoprime (2*c) 3 := ⟨-1,1+2*z,by omega⟩
  obtain ⟨h,hh⟩ := f.shift
  rw [show K=27*B^3+2*c*h by linear_combination hh]
  have h₂₇ : IsCoprime (2*c) 27 := h₃.pow_right (n:=3)
  exact (h₂₇.mul_right f.baseC.pow_right).add_mul_left_right _

theorem Seed.hard (f : Seed c a G B D r v K J s) : (G*K^4)%9=3 := by
  have hG := f.level_residue.2
  have hk : ¬3∣K := by
    intro e
    obtain ⟨a',b',he⟩ := f.thirdK
    have := dvd_mul_of_dvd_right e b'
    omega
  obtain ⟨z,hz⟩ : 9∣G-3 := by omega
  have e : G=3+9*z := by omega
  rcases show 3∣K-1 ∨ 3∣K+1 by omega with ⟨t,ht⟩|⟨t,ht⟩
  · rw [e,show K=1+3*t by omega]
    ring_nf
    omega
  · rw [e,show K= -1+3*t by omega]
    ring_nf
    omega

#print axioms Seed.levelK
#print axioms Seed.baseK
#print axioms Seed.thirdK
#print axioms Seed.shift
#print axioms Seed.reduced
#print axioms Seed.hard

end ThreeCubesResearch.ID.Translate
