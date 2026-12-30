import Dec30NXTorSupply

/-! A second integral polynomial family on the toric cubic at every odd level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree12

def T (n : ℤ) := 1+6*n
def V (n : ℤ) := 1+4*n
def R (n : ℤ) := 1-30*n+216*n^2+2016*n^3+3456*n^4

structure Frame (n u s : ℤ) : Prop where
  left : 2*u=1+3*n
  right : 2*s= -1+15*n+96*n^2+144*n^3

def A (n u : ℤ) := T n*u^2*V n*R n^2
def B (n s : ℤ) := -(T n)^2*s^2*R n
def W (n u s : ℤ) := -4*u*V n^2*s
def C (n u s : ℤ) := 432*n^3*W n u s
def D (n u s : ℤ) := 12*n*T n*u*V n*R n*s

variable {n u s : ℤ}

theorem frame (h : n%2=1) : ∃ u s, Frame n u s := by
  let u := (1+3*n)/2
  have q : 2*u=1+3*n := by unfold u; omega
  exact ⟨u,-u+9*n+48*n^2+72*n^3,q,by linear_combination -q⟩

theorem Frame.row (p : Frame n u s) :
    Row n (A n u) (B n s) (C n u s) (D n u s) := by
  constructor
  · apply mul_left_cancel₀ (show (4:ℤ)≠0 by norm_num)
    calc
      _ = T n*(2*u)^2*V n*R n^2 - T n^2*(2*s)^2*R n -
          1728*n^3*(2*u)*V n^2*(2*s) := by unfold A B C W; ring
      _ = _ := by rw [p.left,p.right]; unfold T V R; ring
  unfold A B C D W
  ring

theorem Frame.residues (p : Frame n u s) :
    n ∣ 4*A n u - 1 ∧ n ∣ 4*B n s + 1 ∧ n ∣ W n u s-1 := by
  have h : W n u s= -(2*u)*V n^2*(2*s) := by unfold W; ring
  have q : 4*A n u = T n*(2*u)^2*V n*R n^2 := by unfold A; ring
  rw [q,h,p.left,p.right]
  have t : T n ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-6,by unfold T; ring⟩
  have v : V n ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-4,by unfold V; ring⟩
  have r : R n ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨30-216*n-2016*n^2-3456*n^3,by unfold R; ring⟩
  have l : 1+3*n ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-3,by ring⟩
  have m : -1+15*n+96*n^2+144*n^3 ≡ -1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-15-96*n-144*n^2,by ring⟩
  refine ⟨Int.modEq_iff_dvd.mp ?_,?_,Int.modEq_iff_dvd.mp ?_⟩
  · simpa using (((t.mul (l.pow 2)).mul v).mul (r.pow 2)).symm
  · rw [show 4*B n s= -(T n)^2*(2*s)^2*R n by unfold B; ring,p.right,← sub_neg_eq_add]
    apply Int.modEq_iff_dvd.mp
    simpa using ((((t.pow 2).neg).mul (m.pow 2)).mul r).symm
  simpa using ((l.neg.mul (v.pow 2)).mul m).symm

#print axioms Frame.row
#print axioms Frame.residues

end Toric.Degree12

end ThreeCubesResearch.NX
