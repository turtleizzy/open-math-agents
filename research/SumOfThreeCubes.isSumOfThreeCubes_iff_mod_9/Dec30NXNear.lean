import Dec30NXHeight

/-! Growth of near-square rows at each power of a chosen modulus. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE

set_option maxHeartbeats 2000000

namespace SplitShift
variable {n g M σ B p T a v A J : ℤ}

def Estimates (g K B σ x c H j : ℤ) : Prop :=
  (K^3*B^8 ≤ 2*(g*c) ∧ g*c ≤ 9*(K^3*B^8)) ∧
  (K^7*B^20 ≤ 24*(g^3*(-x)) ∧ g^3*(-x) ≤ 110*(K^7*B^20)) ∧
  (K^9*B^26 ≤ 72*(g^4*H) ∧ g^4*H ≤ 444*(K^9*B^26)) ∧
  (K^5*B^10 ≤ 48*(g^2*(σ*j)) ∧ g^2*(σ*j) ≤ 8*(K^5*B^10))

theorem Marked.bounds (h : Marked n M g σ B p T a v A J)
    (hg : |n| < g) (hm : 0 < M) (hb : 0 < B) :
    Bounds n g (scale g M) B p T := by
  have gp := lt_of_le_of_lt (abs_nonneg n) hg
  have b : 12*g ≤ scale g M := by
    have e := mul_le_mul_of_nonneg_left (by omega : 1 ≤ M) gp.le
    unfold scale
    linarith only [e,gp]
  exact ⟨hg,b,by omega,h.lowerP,h.upperP.le,h.lowerT,h.upperT.le⟩

/-- The level is fixed. The seed coefficient is fixed across the precisions.
The auxiliary denominator B can grow at each precision. -/
theorem near (hn : n ≠ 0) (hm : 0 < M) (hc : Allowed n M) :
    ∃ g : ℤ, |n| < g ∧ ∀ (k : ℕ) (σ Z : ℤ), σ^2=1 →
      ∃ B x c H j : ℤ, Z < B ∧ 0 < B ∧ M^k ∣ j ∧
        Row n x c (H^2-4*j) ∧ Estimates g (scale g (M^k)) B σ x c H j ∧
        ∃ y z : ℤ, y+z=c ∧ z-y=H ∧ x^3+y^3+z^3=n+3*c*j := by
  obtain ⟨g,hg,h⟩ := ample hn hm hc
  refine ⟨g,hg,fun k σ Z hs => ?_⟩
  obtain ⟨B,p,T,a,v,A,J,hb,r⟩ := h k σ (max Z 0) hs
  have b := lt_of_le_of_lt (le_max_right _ _) hb
  have q := r.bounds hg (pow_pos hm k) b
  obtain ⟨j,hd,hj,hr,y,z,e,f,lev⟩ := r.hit
  have s := r.shift
  refine ⟨B,x (-T) a v,c B v,-A,j,lt_of_le_of_lt (le_max_left _ _) hb,b,hd,by
    rwa [neg_sq],⟨q.bound_c hs s,q.bound_x hs s,q.bound_A hs s,?_⟩,
    y,z,e,by rw [←f]; ring,lev⟩
  obtain ⟨l,u⟩ := q.bound_J hs s
  rw [← hj] at l u
  have pos := q.positive.2.1
  have Kp : 0 < scale g (M^k) := by omega
  constructor <;> linarith only [l,u,show 0 < (scale g (M^k))^5*B^10 by positivity]

#print axioms near
end SplitShift

end ThreeCubesResearch.NX
