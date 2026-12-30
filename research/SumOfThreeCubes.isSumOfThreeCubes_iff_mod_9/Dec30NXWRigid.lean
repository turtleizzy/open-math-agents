import Dec30NXWApprox
import Dec30NXWClear

/-! Infinitely many rational cube values at integer arguments force a polynomial cube when the leading term is a cube. -/

namespace ThreeCubesResearch.NX
open Polynomial Filter

set_option maxHeartbeats 2000000

namespace RigidCube

variable {P Q : ℚ[X]} {m : ℕ} {a : ℚ}

theorem finite_small {f : ℚ → ℚ} (p : Tendsto f atTop atTop) (q : Tendsto f atBot atTop)
    (M : ℚ) : Set.Finite {i : ℤ | f i≤M} := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (p.eventually_gt_atTop M)
  obtain ⟨v,hv⟩ := eventually_atBot.mp (q.eventually_gt_atTop M)
  obtain ⟨b,hb⟩ := exists_int_gt u
  obtain ⟨c,hc⟩ := exists_int_lt v
  refine (Set.finite_Icc c b).subset ?_
  intro i h
  change f i≤M at h
  constructor
  · by_contra! e
    exact not_lt_of_ge h (hv _ ((show (i:ℚ)<c by exact_mod_cast e).trans hc).le)
  by_contra! e
  exact not_lt_of_ge h (hu _ (hb.trans (show (b:ℚ) < i by exact_mod_cast e)).le)

def Values (P : ℚ[X]) := {i : ℤ | ∃ x : ℚ, P.eval (i:ℚ)=x^3}

theorem finite_of_gap (h : (P-Q^3).natDegree<2*Q.natDegree) (v : P≠Q^3) :
    (Values P).Finite := by
  have n := sub_ne_zero.mpr v
  have deg : (P-Q^3).degree<(Q^2).degree := degree_lt_degree (by rw [natDegree_pow];exact h)
  obtain ⟨a,ha,u⟩ := clear_poly P
  obtain ⟨b,hb,t⟩ := clear_poly Q
  have k := finite_small ((Q^2).abs_div_tendsto_atTop_atTop_of_degree_gt _ deg n)
    ((Q^2).abs_div_tendsto_atBot_atTop_of_degree_gt _ deg n) (2*((a*b:ℤ):ℚ))
  refine k.subset ?_
  rintro i ⟨x,hx⟩
  obtain ⟨y,hy⟩ := u.eval_root hx
  obtain ⟨z,hz⟩ := t i
  change |(Q^2).eval (i:ℚ)/(P-Q^3).eval (i:ℚ)|≤2*((a*b:ℤ):ℚ)
  rw [eval_sub,eval_pow,eval_pow,hx]
  apply separate (m:=b*y-a*z) (mul_pos ha hb)
  push_cast
  rw [hy,hz]
  ring

theorem rigidity (hm : 0 < m) (ha : a≠0) (h : P.natDegree=3*m)
    (l : P.leadingCoeff=a^3) (v : (Values P).Infinite) :
    ∃ Q : ℚ[X], P=Q^3 := by
  obtain ⟨Q,q,r⟩ := approximate hm ha h l
  refine ⟨Q,?_⟩
  by_contra e
  exact v (finite_of_gap (by rw [q];exact r) e)

#print axioms finite_of_gap
#print axioms rigidity
end RigidCube

end ThreeCubesResearch.NX
