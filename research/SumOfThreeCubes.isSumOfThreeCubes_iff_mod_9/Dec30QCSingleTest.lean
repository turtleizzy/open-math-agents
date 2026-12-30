import Dec30QCSinglePair
import Dec30QCSingleMod

/-! One shifted divisibility replaces all three output quotients. -/
namespace ThreeCubesResearch.QC

namespace Center

def Test (n p b c d t v a : ℤ) : Prop :=
  modulus b d*det3 n p b c d t v ∣
    target n p b c-a*shift n p b c t v*det3 n p b c d t v

variable {n p b c d t v w a y u : ℤ}

namespace Seed

theorem inverse (hi : Seed n p b c d t v) : ∃ a : ℤ, modulus b d ∣ p^3*a-1 := by
  obtain ⟨a,m,hh⟩ := hi.mod_unit
  exact ⟨a,-m,by linear_combination hh⟩

theorem mod_shift (hi : Seed n p b c d t v) (ha : modulus b d ∣ p^3*a-1) (w : ℤ) :
    modulus b d ∣ Y n p b c t v w ↔ modulus b d ∣ w-a*shift n p b c t v := by
  obtain ⟨m,hm⟩ := mod_cubic b d
  obtain ⟨h,hh⟩ := ha
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨9*a*r-a*m*p*v*w-h*w,?_⟩
    linear_combination 9*a*hr-a*hi.nine w-a*p*v*w*hm-w*hh
  rintro ⟨r,hr⟩
  apply hi.mod_three.dvd_of_dvd_mul_left
  refine ⟨p^3*r+h*shift n p b c t v+m*p*v*w,?_⟩
  linear_combination hi.nine w+p^3*hr+shift n p b c t v*hh+p*v*w*hm

theorem coordinates (hf : Free n) (hi : Seed n p b c d t v)
    (ha : modulus b d ∣ p^3*a-1) (hw : det3 n p b c d t v*w=target n p b c)
    (hs : modulus b d ∣ w-a*shift n p b c t v) :
    ∃ y u : ℤ, Data n p b c d (3*t) v w y u := by
  obtain ⟨u,hu⟩ := hi.third hf hw
  obtain ⟨y,hy⟩ := (hi.mod_iff (hi.pair hf hw)).mpr ((hi.mod_shift ha w).mpr hs)
  refine ⟨y,u,hi.bp,hi.cp,hi.dp,hi.bc,hi.pd,hi.pb,hi.pc,hi.input,?_,hw,?_,?_⟩
  · linear_combination hi.level
  · unfold U at hu
    linear_combination -hu
  · unfold Y at hy
    linear_combination -3*hy

theorem realize (hf : Free n) (hi : Seed n p b c d t v)
    (ha : modulus b d ∣ p^3*a-1) (ht : Test n p b c d t v a) :
    ∃ w y u : ℤ, Data n p b c d (3*t) v w y u := by
  obtain ⟨q,hq⟩ := ht
  refine ⟨a*shift n p b c t v+modulus b d*q,hi.coordinates hf ha ?_ ?_⟩
  · linear_combination -hq
  exact ⟨q,by ring⟩

end Seed

theorem Data.test (hi : Data n p b c d (3*t) v w y u)
    (ha : modulus b d ∣ p^3*a-1) : Test n p b c d t v a := by
  have hy : d*b^3 ∣ Y n p b c t v w := by
    refine ⟨y,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    unfold Y
    linear_combination -hi.pair
  have hm := (hi.seed.mod_shift ha w).mp (dvd_trans (mod_pair b d) hy)
  obtain ⟨r,hr⟩ := hm
  have hw : det3 n p b c d t v*w=target n p b c := hi.weight
  exact ⟨r,by linear_combination det3 n p b c d t v*hr-hw⟩

theorem Seed.test_iff (hf : Free n) (hi : Seed n p b c d t v)
    (ha : modulus b d ∣ p^3*a-1) :
    Test n p b c d t v a ↔ ∃ w y u : ℤ, Data n p b c d (3*t) v w y u :=
  ⟨hi.realize hf ha,by rintro ⟨_,_,_,hd⟩;exact hd.test ha⟩

#print axioms Seed.inverse
#print axioms Seed.mod_shift
#print axioms Seed.coordinates
#print axioms Seed.realize
#print axioms Data.test
#print axioms Seed.test_iff

end Center

end ThreeCubesResearch.QC
