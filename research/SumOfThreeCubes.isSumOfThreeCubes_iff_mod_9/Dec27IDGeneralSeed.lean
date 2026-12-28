import Dec27IDGeneralFrame

/-! Coprimality and the rational denominator for the shifted family. -/
namespace ThreeCubesResearch.ID.Translate

structure Seed (c a G B D r v K J s : ℤ)  : Prop extends Frame c a G B D r v K where
  c3 : c%3=1
  half : G+1=2*J
  sign : r=1+8*a*s
  offset : v= -s+4*a*(2-s^2)
  atG : G∣s
  atJ : J∣s-8*a
  atC : c∣3*s+10

variable {c a G B D r v K J s : ℤ}

theorem Seed.level_residue (f : Seed c a G B D r v K J s) :
    a%3=1 ∧ G%9=3 := by
  have hc := f.c3
  obtain ⟨z,hz⟩ : 3∣c-1 := by omega
  have hc' : c=1+3*z := by omega
  rw [f.level,f.cube,hc']
  ring_nf
  omega

theorem Seed.factor (f : Seed c a G B D r v K J s) :
    IsCoprime G (14*a-1) := by
  have ha := f.level_residue.1
  obtain ⟨z,hz⟩ : 3∣a-1 := by omega
  have h : IsCoprime (14*a-1) 6 := ⟨1,-(7*z+2),by omega⟩
  have h' : IsCoprime (14*a-1) 324 :=
    (show IsCoprime (14*a-1) (6^4) from h.pow_right).of_isCoprime_of_dvd_right
      (by decide : (324:ℤ)∣6^4)
  apply IsCoprime.symm
  apply (h'.add_mul_left_right (128*(14*a+1))).of_isCoprime_of_dvd_right
  exact ⟨196,by rw [f.level];ring⟩

theorem Seed.baseG (f : Seed c a G B D r v K J s) : IsCoprime G B := by
  obtain ⟨e,he⟩ := f.atG
  have h : r=1+8*a*G*e := by rw [f.sign,he];ring
  refine ⟨-(1+8*a*e*(r+1)),2,?_⟩
  linear_combination f.plus + f.minus + (r+1)*h

theorem Seed.baseJ (f : Seed c a G B D r v K J s) : IsCoprime J B := by
  obtain ⟨e,he⟩ := f.atJ
  have h : r=J*(1+8*a*e) := by
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination 2*f.sign + 16*a*he - f.level + f.half
  refine ⟨2+(1+8*a*e)*r,-2,?_⟩
  linear_combination -f.plus-f.minus-f.half-r*h

theorem Seed.baseC (f : Seed c a G B D r v K J s) : IsCoprime (2*c) B :=
  ⟨-(4*c^2*(16*a-v)),1,by linear_combination f.toFrame.pair⟩

theorem Seed.baseD (f : Seed c a G B D r v K J s) : IsCoprime B D := by
  have h := f.baseG.symm.add_mul_left_right (-1)
  rwa [show G+B*(-1)=D by linear_combination -f.plus] at h

theorem Seed.coordinate (f : Seed c a G B D r v K J s) :
    IsCoprime (2*c) (Y a B D+Z G r) := by
  have h : IsCoprime (2*c) G := by
    refine ⟨-64*c^2*a,1,?_⟩
    linear_combination f.level + 128*a*f.cube
  have h' : IsCoprime (2*c) r := by
    refine ⟨-4*c^2*s,1,?_⟩
    linear_combination f.sign + 8*s*f.cube
  rw [add_comm]
  have he : Y a B D=2*c*(4*c^2*(B+v)) := by
    unfold Y
    linear_combination f.root + 8*(B+v)*f.cube
  rw [he]
  exact (h.mul_right h').add_mul_left_right _

#print axioms Seed.level_residue
#print axioms Seed.factor
#print axioms Seed.baseG
#print axioms Seed.baseJ
#print axioms Seed.baseD
#print axioms Seed.coordinate

end ThreeCubesResearch.ID.Translate
