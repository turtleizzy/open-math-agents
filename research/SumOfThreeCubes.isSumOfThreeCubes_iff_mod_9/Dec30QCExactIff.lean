import Dec30QCExactTransfer
import Dec30QCExactTwo
import Dec30QCRatIff

/-! A single ordinary determinant divisibility after filtering only the denominator. -/
namespace ThreeCubesResearch.QC

namespace Center

open SumOfThreeCubes

def Allowed (b c d n : ℤ) : Prop := (2 ∣ d → ¬2 ∣ n) ∧ outer d ∣ theta b c n

variable {n p b c d t v w y u : ℤ} {z : ℚ}

theorem Data.allowed (hf : Free n) (hi : Data n p b c d (3*t) v w y u) :
    Allowed b c d n := by
  refine ⟨hi.parity hf,?_⟩
  apply (hi.seed.theta_iff hf (hi.parity hf) hi.denominator hi.weight).mpr
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  unfold Y
  linear_combination -hi.pair

namespace Seed

theorem raw_coordinates (hf : Free n) (hi : Seed n p b c d t v)
    (hd : Allowed b c d n) (hw : det3 n p b c d t v*w=target n p b c) :
    ∃ y u : ℤ, Data n p b c d (3*t) v w y u := by
  obtain ⟨u,hu⟩ := hi.third hf hw
  obtain ⟨y,hy⟩ := (hi.theta_iff hf hd.1 (dvd_trans (dvd_outer d) hd.2) hw).mp hd.2
  refine ⟨y,u,hi.bp,hi.cp,hi.dp,hi.bc,hi.pd,hi.pb,hi.pc,hi.input,?_,hw,?_,?_⟩
  · linear_combination hi.level
  · unfold U at hu
    linear_combination -hu
  · unfold Y at hy
    linear_combination -3*hy

theorem raw_iff (hf : Free n) (hi : Seed n p b c d t v) :
    (Allowed b c d n ∧ det3 n p b c d t v ∣ target n p b c) ↔
      ∃ w y u : ℤ, Data n p b c d (3*t) v w y u := by
  constructor
  · rintro ⟨hd,w,hw⟩
    exact ⟨w,hi.raw_coordinates hf hd hw.symm⟩
  rintro ⟨w,y,u,hd⟩
  exact ⟨hd.allowed hf,w,hd.weight.symm⟩

theorem raw_represents (hf : Free n) (hi : Seed n p b c d t v)
    (hd : Allowed b c d n) (hw : det3 n p b c d t v ∣ target n p b c) :
    IsSumOfThreeCubes n := by
  obtain ⟨_,_,_,h⟩ := (hi.raw_iff hf).mp ⟨hd,hw⟩
  exact h.represents

end Seed

theorem exact_iff (hn : Hard n) (hf : Free n) (hz : z ≠ 0) :
    (∃ x y u : ℤ, SecantMap.ImageAt n (x+y) (x-y) u z) ↔
    ∃ p b c d t v : ℤ, Seed n p b c d t v ∧ z=(b:ℚ)/c ∧
      Allowed b c d n ∧ det3 n p b c d t v ∣ target n p b c := by
  constructor
  · rintro ⟨x,y,u,h⟩
    obtain ⟨p,b,c,d,k,v,w,hi,_,he⟩ := (image_integer_iff hn hf hz).mp h
    obtain ⟨t,rfl⟩ := hi.k3 hn
    exact ⟨p,b,c,d,t,v,hi.seed,he,(hi.seed.raw_iff hf).mpr ⟨w,y,u,hi⟩⟩
  rintro ⟨p,b,c,d,t,v,hi,he,hd⟩
  obtain ⟨w,y,u,hh⟩ := (hi.raw_iff hf).mp hd
  exact ⟨d^2*w-y,y,u,(image_integer_iff hn hf hz).mpr
    ⟨p,b,c,d,3*t,v,w,hh,by ring,he⟩⟩

#print axioms Data.allowed
#print axioms Seed.raw_coordinates
#print axioms Seed.raw_iff
#print axioms Seed.raw_represents
#print axioms exact_iff

end Center

end ThreeCubesResearch.QC
