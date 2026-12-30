import Dec30QCSingleTest
import Dec30QCRatIff

/-! Exact single-test description at a fixed input coordinate, without assuming an output triple. -/
namespace ThreeCubesResearch.QC

namespace Center

open SumOfThreeCubes

variable {n p b c d t v a : ℤ} {z : ℚ}

theorem Seed.test_represents (hf : Free n) (hi : Seed n p b c d t v)
    (ha : modulus b d ∣ p^3*a-1) (ht : Test n p b c d t v a) :
    IsSumOfThreeCubes n := by
  obtain ⟨_,_,_,hd⟩ := hi.realize hf ha ht
  exact hd.represents

theorem Seed.test_denominator (hf : Free n) (hi : Seed n p b c d t v)
    (ha : modulus b d ∣ p^3*a-1) (ht : Test n p b c d t v a) :
    d ∣ theta b c n := by
  obtain ⟨_,_,_,hd⟩ := hi.realize hf ha ht
  exact hd.denominator

theorem single_iff (hn : Hard n) (hf : Free n) (hz : z ≠ 0) :
    (∃ x y u : ℤ, SecantMap.ImageAt n (x+y) (x-y) u z) ↔
    ∃ p b c d t v a : ℤ, Seed n p b c d t v ∧ z=(b:ℚ)/c ∧
      modulus b d ∣ p^3*a-1 ∧ Test n p b c d t v a := by
  constructor
  · rintro ⟨x,y,u,h⟩
    obtain ⟨p,b,c,d,k,v,w,hi,_,he⟩ := (image_integer_iff hn hf hz).mp h
    obtain ⟨t,rfl⟩ := hi.k3 hn
    obtain ⟨a,ha⟩ := hi.seed.inverse
    exact ⟨p,b,c,d,t,v,a,hi.seed,he,ha,hi.test ha⟩
  rintro ⟨p,b,c,d,t,v,a,hi,he,ha,ht⟩
  obtain ⟨w,y,u,hd⟩ := hi.realize hf ha ht
  exact ⟨d^2*w-y,y,u,(image_integer_iff hn hf hz).mpr
    ⟨p,b,c,d,3*t,v,w,hd,by ring,he⟩⟩

theorem Seed.ordinary (hf : Free n) (hi : Seed n p b c 1 t v) :
    det3 n p b c 1 t v ∣ target n p b c ↔
      ∃ w y u : ℤ, Data n p b c 1 (3*t) v w y u := by
  have hm : modulus b 1=1 := by simp [modulus]
  have ha : modulus b 1 ∣ p^3*0-1 := by rw [hm];exact one_dvd _
  simpa only [Test,hm,one_mul,zero_mul,sub_zero] using hi.test_iff hf ha

#print axioms Seed.test_represents
#print axioms Seed.test_denominator
#print axioms single_iff
#print axioms Seed.ordinary

end Center

end ThreeCubesResearch.QC
