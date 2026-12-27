import Dec27TransferStable

/-! Choosing the corrections with pairwise disjoint prime support. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

open Finset
variable {b K d : ℤ} {P M : ℕ} {A B : Eis}

def Covers (b : ℤ) (P M : ℕ) (K : ℤ) (A : Eis) :=
  ∃ U : Eis, ∃ d : ℤ, K=U.norm*d ∧ IsCoprime U.norm d ∧
    Primitive U ∧ Good b P U.norm ∧ Rel M U A

theorem Covers.extend (h : Covers b P M K A) (hc : IsCoprime K d) :
    Covers b P M (K*d) A := by
  obtain ⟨U,q,e,cp,pu,hu,hr⟩ := h
  have u := hc.of_isCoprime_of_dvd_left (show U.norm∣K from ⟨q,e⟩)
  exact ⟨U,q*d,by rw [e,mul_assoc],cp.mul_right u,pu,hu,hr⟩

theorem supply_fin (b : ℤ) (P M : ℕ) (s : Finset (ZMod M × ZMod M)) :
    ∃ K : ℤ, Good b P K ∧ ∀ A : Eis, Abundant b M A → tag M A∈s → Covers b P M K A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Good.one b P,fun _ _ h => (notMem_empty _ h).elim⟩
  | @insert t s ht ih =>
    obtain ⟨D,hD,hd⟩ := ih
    by_cases h : ∃ A : Eis, Abundant b M A ∧ tag M A=t
    · obtain ⟨A,ha,he⟩ := h
      obtain ⟨V,hv,pv,ev⟩ := ha (max P D.natAbs)
      have cp := hv.separate hD.pos.ne' (le_max_right ..)
      have v := hv.weaken (le_max_left P D.natAbs)
      refine ⟨D*V.norm,hD.mul v,?_⟩
      intro B hb mem
      rcases Finset.mem_insert.mp mem with m|m
      · exact ⟨V,D,mul_comm _ _,cp.symm,pv,v,ev.trans (same (he.trans m.symm))⟩
      exact (hd B hb m).extend cp
    refine ⟨D,hD,?_⟩
    intro B hb mem
    exact hd B hb ((Finset.mem_insert.mp mem).resolve_left (fun g => h ⟨B,hb,g⟩))

structure Reserve (b : ℤ) (P M : ℕ) (K : ℤ) : Prop where
  good : Good b P K
  covers : ∀ A : Eis, Good b P A.norm → Covers b P M K A

theorem reserve (r : Range b P M) :
    ∃ Q N : ℕ, P≤Q ∧ M∣N ∧ Range b Q N ∧ ∃ K : ℤ, Reserve b Q M K := by
  have : NeZero M := ⟨r.pos.ne'⟩
  obtain ⟨S,ps,ok⟩ := stable r
  obtain ⟨Q,N,sq,mn,r'⟩ := enlarge r.ne S M r.pos
  obtain ⟨D,hD,h⟩ := supply_fin b Q M Finset.univ
  exact ⟨Q,N,ps.trans sq,mn,r',D,hD,fun A ha => h A (ok A (ha.weaken sq)) (mem_univ _)⟩

#print axioms reserve

end ThreeCubesResearch.ResidualTransfer
