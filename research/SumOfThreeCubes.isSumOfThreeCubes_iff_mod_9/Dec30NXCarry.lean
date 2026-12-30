import Dec30NXExchange
import Dec27MarkedRows

/-! A square test from an exchange pair with negative cofactor. -/

namespace ThreeCubesResearch.NX
open ICN MarkedShift

set_option maxHeartbeats 2000000

namespace Exchange

variable {n t B w r A : ℤ}

structure Data (n B t w r A : ℤ) : Prop extends Pair n B t where
  hw : t^3-n = 9*w
  hr : t*r = 9*B^3*w-2
  ha : B*A = r*(2*w*r^2-t)

theorem Pair.data (h : Pair n B t) : ∃ w r A, Data n B t w r A := by
  obtain ⟨w,hw⟩ := h.t9
  obtain ⟨s,hs⟩ := h.dt
  let r := t^2*B^3-s
  have hr : t*r=9*B^3*w-2 := by
    unfold r
    linear_combination B^3*hw + hs
  have hb : B ∣ 2*w*r^2-t := by
    apply h.cp.pow_right.dvd_of_dvd_mul_left (y:=(3*t)^2)
    obtain ⟨k,hk⟩ := h.db
    refine ⟨18*w*(t*r-2)*(9*B^2*w)-k,?_⟩
    linear_combination 18*w*(t*r-2)*hr - 8*hw - hk
  obtain ⟨a,ha⟩ := hb
  exact ⟨w,r,r*a,h,hw,hr,by rw [ha]; ring⟩

def x (t w r : ℤ) := t-3*w*r^2

def c (B w : ℤ) := 9*B^2*w

def j (B w : ℤ) := 3*B*w

theorem Data.parity (h : Data n B t w r A) : A ≡ c B w [ZMOD 2] := by
  have e : B*A ≡ B*(c B w) [ZMOD 2] := by
    apply Int.modEq_iff_dvd.mpr
    unfold c
    rw [h.ha]
    exact ⟨t*r+1-w*r^3,by linear_combination -h.hr⟩
  simpa using (h.oddB.symm.mul_right A).trans (e.trans (h.oddB.mul_right _))

theorem Data.row (h : Data n B t w r A) :
    HitRow n 1 (x t w r) (c B w) A (12*j B w) := by
  have hz : 3*c B w*(A^2-4*j B w)=4*(n-(x t w r)^3)-(c B w)^3 := by
    unfold x c j
    have ha := congrArg (fun z : ℤ => z^2) h.ha
    linear_combination 27*w*ha-9*w*(9*B^3*w+t*r-2)*h.hr+4*h.hw
  let y := (c B w+A)/2
  have he : A=2*y-c B w := by
    have hp := h.parity
    change A % 2 = c B w % 2 at hp
    unfold y
    omega
  refine ⟨j B w,one_dvd _,rfl,⟨?_,hz⟩,y,c B w-y,by ring,by omega,?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨c B w*y-y^2+j B w,by rw [he];ring⟩
  rw [he] at hz
  linarith only [hz]

#print axioms Pair.data
#print axioms Data.parity
#print axioms Data.row

end Exchange

end ThreeCubesResearch.NX
