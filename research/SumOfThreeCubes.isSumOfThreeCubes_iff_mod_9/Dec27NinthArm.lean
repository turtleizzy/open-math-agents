import Dec27NinthBound

/-! Unbounded primitive directions adapted to cubic residues of the target. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n v L w : ℤ}

structure Arm (n v L w : ℤ) : Prop where
  slope : L=3*v^2+1
  even : 2∣v
  residue : L∣w^3-n
  unit : IsCoprime L w

def turn (v L : ℤ) := (2*L+1)*v
def alpha (v L : ℤ) := turn v L-1
def beta (v L : ℤ) := -turn v L-1

theorem explicit (n b : ℤ) (hb : 2∣b) :
    Arm n (3*n*b^3) (27*n^2*b^6+1) (-3*n*b^2) := by
  refine ⟨by ring,dvd_mul_of_dvd_right (hb.trans (dvd_pow_self _ (by decide : 3≠0))) _,
    ⟨-n,by ring⟩,⟨1,9*n*b^4,by ring⟩⟩

theorem Arm.pos (h : Arm n v L w) : 0<L := by
  rw [h.slope]
  positivity

theorem Arm.odd (h : Arm n v L w) : IsCoprime L 2 := by
  obtain ⟨k,he⟩ := h.even
  refine ⟨1,-6*k^2,?_⟩
  rw [h.slope,he]
  ring

theorem Arm.distinct (h : Arm n v L w) : IsCoprime L 3 := by
  exact ⟨1,-v^2,by rw [h.slope];ring⟩

theorem Arm.direction (h : Arm n v L w) :
    F (alpha v L) (beta v L) (2*L)=6*L := by
  unfold alpha beta turn F
  rw [h.slope]
  ring

theorem Arm.primitive (h : Arm n v L w) : IsCoprime (alpha v L) (beta v L) := by
  have hx : 2∣turn v L := dvd_mul_of_dvd_right h.even _
  obtain ⟨k,hk⟩ := hx
  refine ⟨k,k-1,?_⟩
  unfold alpha beta
  rw [hk]
  ring

theorem long (n : ℤ) (hn : n≠0) (K : ℤ) :
    ∃ v L w, Arm n v L w ∧ K<L := by
  let b := 2*(|K|+1)
  refine ⟨_,_,_,explicit n b (dvd_mul_right _ _),?_⟩
  have hb : 1≤b := by unfold b;linarith [abs_nonneg K]
  have nb : b^1≤b^6 := pow_le_pow_right₀ hb (by decide)
  rw [pow_one] at nb
  have pn : 0<n^2 := by positivity
  have c := mul_le_mul_of_nonneg_right (show 1≤n^2 by omega) (show 0≤b^6 by positivity)
  unfold b at *
  linarith [le_abs_self K,abs_nonneg K]

#print axioms Arm.direction
#print axioms Arm.primitive
#print axioms long

end ThreeCubesResearch.Ninth
