import Dec30CBChoice

/-! The positive levels in the construction lie strictly between consecutive integral cubes. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Family

def top (t : ℤ) := 9*t^8+12*t^5+11*t^2
def target (t : ℤ) :=
  (t-1)^3+((-t)^3-1)*((-t)*radius ((-t)^3-1))^3

theorem gaps {t : ℤ} (ht : 2≤t) :
    top t^3 < 27*target t ∧ 27*target t < (top t+3)^3 := by
  let u := t-1
  have up : 0<u := by unfold u;omega
  have et : t=u+1 := by unfold u;ring
  rw [et]
  unfold top target radius
  constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity

theorem noncube {t : ℤ} (ht : 2≤t) (i : 3 ∣ t) (q : ℤ) : target t≠q^3 := by
  intro h
  obtain ⟨a,b⟩ := gaps ht
  rw [h,show 27*q^3=(3*q)^3 by ring] at a b
  have inc : StrictMono (fun m : ℤ => m^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
  have l : top t < 3*q := inc.lt_iff_lt.mp a
  have g : 3*q < top t+3 := inc.lt_iff_lt.mp b
  have k : 3 ∣ top t := by
    obtain ⟨j,r⟩ := i
    exact ⟨3*t^8+4*t^5+11*t*j,by unfold top;rw [r];ring⟩
  omega

theorem sums {t : ℤ} (ht : 2≤t) :
    let b := (-t)^3-1
    let r := radius b
    (t^2*r)^3+(t*r)^3+(t-1)^3=target t ∧
    first b<0 ∧ 0<second b ∧ t<target t := by
  let u := t-2
  have up : 0≤u := by unfold u;omega
  have et : t=u+2 := by unfold u;ring
  rw [et]
  dsimp only
  unfold target first second radius
  refine ⟨by ring,?_,?_,?_⟩ <;> apply sub_pos.mp <;> ring_nf <;> positivity

#print axioms gaps
#print axioms noncube
#print axioms sums
end Family

end ThreeCubesResearch.Bridge
