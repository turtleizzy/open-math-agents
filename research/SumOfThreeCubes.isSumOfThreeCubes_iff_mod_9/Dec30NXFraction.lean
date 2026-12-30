import Dec27MarkedTower

/-! An integral row from a rational coefficient a / B in the split translation. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

structure SplitShift (n g B P t a v A J : ℤ) : Prop where
  level : n = t^3 + g*v
  coefficient : P = B^3*t^2 + 3*g*a
  difference : B*A = 3*a*(2*a^2*v-t)
  displacement : B^2*J = B^6*v^2 - 9*a^2*t^2 - 4*g

namespace SplitShift

variable {n g B P t a v A J M : ℤ}

def x (t a v : ℤ) := t - 3*a^2*v

def c (B v : ℤ) := B^2*v

theorem formula (h : SplitShift n g B P t a v A J) :
    g^2*B^2*J = (B^3*n-P*t)*(B^3*n+P*t-2*B^3*t^3)-4*g^3 := by
  rw [h.level,h.coefficient]
  linear_combination g^2*h.displacement

private theorem parity (h : SplitShift n g B P t a v A J)
    (b : B ≡ 1 [ZMOD 2]) (d : 12 ∣ J) : A ≡ c B v [ZMOD 2] := by
  obtain ⟨j,rfl⟩ := d
  have e : (B*A)^2 ≡ (B*c B v)^2 [ZMOD 2] := by
    apply Int.modEq_iff_dvd.mpr
    unfold c
    rw [h.difference]
    refine ⟨6*B^2*j+2*g+18*a^4*t*v-18*a^6*v^2,?_⟩
    linear_combination -h.displacement
  have f (z : ℤ) : z^2 ≡ z [ZMOD 2] := by
    change z^2 ≡ z [ZMOD ((2:ℕ):ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_pow]
    exact (by decide +kernel : ∀ w : ZMod 2, w^2=w) _
  simpa using (b.symm.mul_right A).trans <|
    (f _).symm.trans <| e.trans <| (f _).trans (b.mul_right _)

theorem row (h : SplitShift n g B P t a v A J)
    (b : B ≡ 1 [ZMOD 2]) (d : 12*M ∣ J) :
    HitRow n M (x t a v) (c B v) A J := by
  have hp := h.parity b (dvd_trans (dvd_mul_right _ _) d)
  obtain ⟨k,hk⟩ := d
  let j := M*k
  have hj : 12*j = J := by unfold j; rw [hk,mul_assoc]
  have hz : 3*c B v*(A^2-4*j) = 4*(n-(x t a v)^3) - (c B v)^3 := by
    unfold x c
    have ha := congrArg (fun q : ℤ => q^2) h.difference
    linear_combination 3*v*ha - v*h.displacement - 4*h.level - B^2*v*hj
  let y := (c B v+A)/2
  have he : A = 2*y-c B v := by
    change A % 2 = c B v % 2 at hp
    unfold y
    omega
  refine ⟨j,dvd_mul_right _ _,hj,⟨?_,hz⟩, y,c B v-y,by ring,by omega,?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨c B v*y-y^2+j,by rw [he]; ring⟩
  rw [he] at hz
  linarith only [hz]

#print axioms formula
#print axioms row

end SplitShift

end ThreeCubesResearch.NX
