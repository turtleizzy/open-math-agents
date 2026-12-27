import Dec27IndexDegree

/-! Two descent steps. A congruence has a solution of small total degree,
and a cofactor of degree prime to three supplies another prime polynomial. -/
namespace ThreeCubesResearch.CubicIndex
open Polynomial

noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι] {p q : K[X]}

theorem prime_factor (hq : ¬3 ∣ q.natDegree) :
    ∃ r : K[X], Irreducible r ∧ r ∣ q ∧ ¬3 ∣ r.natDegree := by
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
  | h d ih =>
    have h0 : q≠0 := by intro h; simp [h] at hq
    have hu : ¬IsUnit q := fun e => hq (by rw [natDegree_eq_zero_of_isUnit e]; simp)
    obtain ⟨r,hr,t,ht⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    by_cases he : 3 ∣ r.natDegree
    · have ht' : t ≠ 0 := right_ne_zero_of_mul (ht ▸ h0 : r*t ≠ 0)
      have heq : q.natDegree=r.natDegree+t.natDegree := by
        rw [ht,natDegree_mul hr.ne_zero ht']
      have hlt : t.natDegree < d := by have := hr.natDegree_pos; omega
      obtain ⟨a,ha,hb,hc⟩ := ih _ hlt (q:=t) (by omega) rfl
      exact ⟨a,ha,dvd_trans hb ⟨r,ht.trans (mul_comm _ _)⟩,hc⟩
    · exact ⟨r,hr,⟨t,ht⟩,he⟩

variable {w : ι → K} {l : ι → Fin 3 → K} {a b : Fin 3 → K[X]}

def Hit (w : ι → K) (l : ι → Fin 3 → K) (p : K[X]) (a : Fin 3 → K[X]) : Prop :=
  p ∣ form w l a ∧ ∃ i, ¬p ∣ a i

theorem Hit.nonzero (ha : Hit w l p a) (he : EmptyForm w l) :
    form w l a ≠ 0 ∧ 3 ∣ (form w l a).natDegree := by
  obtain ⟨i,hi⟩ := ha.2
  exact exact_degree he ⟨i,fun e => hi (by rw [e]; exact dvd_zero _)⟩

theorem Hit.change (ha : Hit w l p a) {u : AdjoinRoot p}
    (hb : ∃ i, ¬p ∣ b i)
    (ht : ∀ i, AdjoinRoot.mk p (b i)=u*AdjoinRoot.mk p (a i)) :
    Hit w l p b := by
  refine ⟨AdjoinRoot.mk_eq_zero.mp ?_,hb⟩
  have h : AdjoinRoot.mk p (form w l b)=u^3*AdjoinRoot.mk p (form w l a) := by
    unfold form
    rw [map_sum,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : AdjoinRoot.mk p (lin (l i) b)=u*AdjoinRoot.mk p (lin (l i) a) := by
      unfold lin
      rw [map_sum,map_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul,map_mul,ht j]; ring
    rw [map_mul,map_mul,map_pow,map_pow,h1]; ring
  rw [h,AdjoinRoot.mk_eq_zero.mpr ha.1,mul_zero]

theorem Hit.shorten (hp : Irreducible p) (hd : ¬3 ∣ p.natDegree) (ha : Hit w l p a) :
    ∃ b, Hit w l p b ∧ (form w l b).natDegree < 2*p.natDegree := by
  let m := 2*p.natDegree/3
  have hm : m < p.natDegree := by have := hp.natDegree_pos; unfold m; omega
  have hs : 2*p.natDegree < 3*(m+1) := by unfold m; omega
  obtain ⟨b,u,hb,hk,he⟩ := short hp hm hs a ha.2
  exact ⟨b,ha.change hk he,(total_degree hb w l).trans_lt (by unfold m; omega)⟩

#print axioms prime_factor
#print axioms Hit.shorten

end
end ThreeCubesResearch.CubicIndex
