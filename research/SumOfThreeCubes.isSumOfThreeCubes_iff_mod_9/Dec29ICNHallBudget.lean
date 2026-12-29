import Dec29ICNHallShape

/-! The three degree inequalities yield a positive lower bound. -/
namespace ThreeCubesResearch.ICN.Hall.Barrier
open Polynomial

theorem budget {m a c g w v r k : ℕ} (hm : 0 < m)
    (hmv : v+c=w+m) (hA : a+g=c+6*m) (hr : 2*v=g+r)
    (h : 2*a+5*w+6*c+2*r+1 ≤ 3*a+6*w+k)
    (s : 2*a+5*w+6*c+2*r+(a+g)+1 ≤ 3*a+6*w+max k (9*c+3*r))
    (e : k < 9*c+3*r → c+2*w ≥ 5*m+1) :
    3*(27*m+c+2*w)+327 ≤ 151*k+3*g := by
  by_cases h0 : k < 9*c+3*r
  · have u := e h0
    rw [max_eq_right h0.le] at s
    have q : 2*g+1 ≤ 3*w+c+2*m := by omega
    have z : 3*w+c+3 ≤ 2*k+6*m := by omega
    have t : w+3*c+1 ≤ k+4*m := by omega
    omega
  rw [max_eq_left (le_of_not_gt h0)] at s
  have q : w+4*c+2*m+1 ≤ k := by omega
  omega

theorem estimate {a w c r v g : P} {m : ℕ} (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : c ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0) (hg : g ≠ 0)
    (hm : 0 < m) (hmv : v.natDegree+c.natDegree = w.natDegree+m)
    (hA : a.natDegree+g.natDegree = c.natDegree+6*m)
    (rel : v^2 = g*r)
    (hz : gap a w c r (f (a*g) c) ≠ 0)
    (hs : second a w c r (8*(a*g)+13*c) ≠ 0) :
    3*(27*m+c.natDegree+2*w.natDegree)+327 ≤
      151*(gap a w c r (f (a*g) c)).natDegree+3*g.natDegree := by
  have hp := congrArg natDegree rel
  rw [natDegree_pow,natDegree_mul hg hr] at hp
  have dA := natDegree_mul ha hg
  have big : c.natDegree < (a*g).natDegree := by omega
  obtain ⟨dl,dh,_,_⟩ := shapes big hc
  have dm : (main a w).natDegree = 3*a.natDegree+6*w.natDegree := by
    unfold main
    rw [natDegree_mul (pow_ne_zero _ ha) (pow_ne_zero _ hw),natDegree_pow,natDegree_pow]
  by_cases lo : (gap a w c r (f (a*g) c)).natDegree < (main a w).natDegree
  · have d1 := main_estimate _ ha hw hc hr hz lo
    have b : 8*(a*g)+13*c ≠ 0 := by
      intro q
      rw [q,natDegree_zero] at dh
      omega
    have u : (second a w c r (8*(a*g)+13*c)).natDegree ≤
        max (gap a w c r (f (a*g) c)).natDegree (9*c.natDegree+3*r.natDegree) := by
      rw [complete]
      refine natDegree_add_le _ _ |>.trans ?_
      rw [natDegree_mul (by norm_num) hz,natDegree_ofNat,zero_add,
        natDegree_mul (by simp [hc]) (pow_ne_zero _ hr),
        natDegree_mul (by norm_num) (pow_ne_zero _ hc),natDegree_ofNat,zero_add,
        natDegree_pow,natDegree_pow]
    have l2 : (second a w c r (8*(a*g)+13*c)).natDegree < (main a w).natDegree := by omega
    have d2 := second_estimate ha hw hc hr b hs l2
    refine budget hm hmv hA hp (by omega) (by omega) ?_
    intro low
    obtain ⟨n,e⟩ := degree_after_next rel hg hw hc big (by omega)
    have nl : 4*(a*g)-13*c ≠ 0 := by
      intro q
      rw [q,natDegree_zero] at dl
      omega
    have low' : (shift (4*(a*g)-13*c) w c v).natDegree < ((4*(a*g)-13*c)*w^6).natDegree := by
      rw [natDegree_mul nl (pow_ne_zero _ hw),natDegree_pow]
      omega
    have d3 := shift_estimate nl hw hc hv n low'
    omega
  omega

#print axioms budget
#print axioms estimate
end ThreeCubesResearch.ICN.Hall.Barrier
