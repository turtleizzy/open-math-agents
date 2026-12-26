import Dec26FlexTangent

/-! A positive and a nonpositive root of the same quartic. -/
namespace ThreeCubesResearch.Flex

def gap (k w : ℚ) := w^2+2*k*w+4*k^2
def splitDiff (c k w : ℚ) := w^3-8*k^3+6*c*k
def cubeDiff (c k w : ℚ) := (w+2*k)*gap k w-2*c*(w+k)
def regular (k w : ℚ) : Prop := k+w≠0 ∧ 2*k-w≠0 ∧ w≠0

theorem gap_pos {k w : ℚ} (ne : k+w≠0) : 0<gap k w := by
  unfold gap
  nlinarith [sq_pos_of_ne_zero ne,sq_nonneg k]

theorem bridge (c k w : ℚ) :
    4*c^3-splitDiff c k w^2 =
      4*(c-gap k w)^3+3*cubeDiff c k w^2 := by
  unfold splitDiff cubeDiff gap
  ring

theorem roots (c k w : ℚ) :
    let h := c-gap k w
    let g := cubeDiff c k w
    let i := first h g (k+w)
    let j := second h g (k+w)
    i=k^4+k*w^3 ∧ j=8*k^6-20*k^3*w^3-w^6 ∧
    delta i j=(w*(w^3-8*k^3))^3 ∧
    form i j ((k+w)^2)=0 ∧ form i j (-3*k^2)=0 ∧
    rad h g (k+w)=(2*k-w)^3 := by
  dsimp
  have hi : first (c-gap k w) (cubeDiff c k w) (k+w)=k^4+k*w^3 := by
    unfold first skew cubeDiff gap
    ring
  have hj : second (c-gap k w) (cubeDiff c k w) (k+w)=8*k^6-20*k^3*w^3-w^6 := by
    unfold second skew cubeDiff gap
    ring
  exact ⟨hi,hj,by rw [hi,hj]; unfold delta; ring,(line_data _ _ _).1,
    by rw [hi,hj]; unfold form; ring,by unfold rad skew cubeDiff gap; ring⟩

theorem delta_ne {k w : ℚ} (he : regular k w) :
    (w*(w^3-8*k^3))^3≠0 := by
  have nn := mul_ne_zero (neg_ne_zero.mpr he.2.1) (gap_pos he.1).ne'
  rw [show -(2*k-w)*gap k w=w^3-8*k^3 by unfold gap;ring] at nn
  exact pow_ne_zero 3 (mul_ne_zero he.2.2 nn)

theorem transfer_iff {h g : ℚ} :
    (∃ q t : ℚ, q≠0 ∧ t≠0 ∧ skew h g q≠0 ∧ rad h g q=t^3) ↔
      ∃ k w : ℚ, regular k w ∧ g=cubeDiff (h+gap k w) k w := by
  constructor
  · rintro ⟨q,t,nq,nt,ns,he⟩
    let k := (q+t)/3
    let w := (2*q-t)/3
    have nk : k+w=q := by unfold k w; ring
    have ht : 2*k-w=t := by unfold k w; ring
    have nw : w≠0 := by
      intro e
      have n : t=2*q := by linear_combination -ht+2*nk-3*e
      rw [n] at he
      unfold rad at he
      exact ns (by linear_combination he/9)
    refine ⟨k,w,⟨nk.trans_ne nq,ht.trans_ne nt,nw⟩,?_⟩
    have er := (roots (h+gap k w) k w).2.2.2.2.2
    rw [add_sub_cancel_right,nk,ht] at er
    unfold rad skew at he er
    linear_combination (he-er)/9
  · rintro ⟨k,w,hk,rfl⟩
    have hr := (roots (h+gap k w) k w).2.2.2.2.2
    rw [add_sub_cancel_right] at hr
    refine ⟨k+w,2*k-w,hk.1,hk.2.1,?_,hr⟩
    rw [show skew h (cubeDiff (h+gap k w) k w) (k+w)= -w*gap k w by
      unfold skew cubeDiff gap; ring]
    exact mul_ne_zero (neg_ne_zero.mpr hk.2.2) (gap_pos hk.1).ne'

theorem split_exists {h g : ℚ} (hh : h≠0) (hg : g≠0)
    (he : 3*h^3+2*g^2≠0) :
    ∃ k w : ℚ, regular k w ∧ g=cubeDiff (h+gap k w) k w :=
  transfer_iff.mp (cube_branch hh hg he)

#print axioms bridge
#print axioms roots
#print axioms transfer_iff
#print axioms split_exists

end ThreeCubesResearch.Flex
