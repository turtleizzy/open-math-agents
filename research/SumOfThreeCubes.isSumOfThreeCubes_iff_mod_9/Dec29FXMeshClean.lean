import Dec29FXMeshSlice

/-! Removing at most forty primes where a line denominator has high valuation. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact Finset

def Accurate (T : ℕ → Vec) (p t u : ℕ) (A : Vec) (D : ℤ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ k : ℕ, t^u ≤ p^k ∧ p^k ∣ q ∧
    ∀ i, (p:ℤ)^k ∣ A i-D*T q i

def Winner (T : ℕ → Vec) (S : Finset ℕ) (t : ℕ) : Prop :=
  ∃ (V : Finset ℕ) (Y : QVec), V ⊆ S ∧ S.card ≤ 9 * (V.card + 40) ∧
    Low Y t ∧ Fits T Y V t

variable {T : ℕ → Vec} {n D C : ℤ} {A : Vec} {S U : Finset ℕ}
  {L : Equations} {p m t M w b : ℕ} {X : QVec}

theorem matching_power (tp : 2 ≤ t) (hm : M^2 ≤ t)
    (hp : p.Prime) (pm : p ≤ M) :
    ∃ j : ℕ, t^18 ≤ p^j ∧ p^j ≤ t^19 := by
  have pos : 0 < t := by omega
  let j := atExp (t^36) hp
  have a : Band (t^36) M (p^j) := atExp.band hp pm (pow_pos pos _)
  refine ⟨j,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact a.1
  · apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    apply a.2.trans
    calc
      M^4*t^36 = (M^2)^2*t^36 := by rw [←pow_mul]
      _ ≤ t^2*t^36 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
      _ = (t^19)^2 := by rw [←pow_add,←pow_mul]

theorem bad_factor (f : Family n C T) (tp : 2 ≤ t) (hm : M^2 ≤ t)
    (hp : p.Prime) (pm : p ≤ M)
    (good : Accurate T p t (w+19) A D)
    (bad : ¬ Approx T (ratio (Square A) (D^2)) p t) :
    ∃ l : ℕ, t^w ≤ p^l ∧ (p:ℤ)^l ∣ D := by
  obtain ⟨q,qp,k,big,d,raw⟩ := good
  obtain ⟨j,prec,small⟩ := matching_power tp hm hp pm
  have le : j ≤ k := by
    by_contra! z
    exact (Nat.pow_lt_pow_right hp.one_lt z).not_ge (small.trans
      ((Nat.pow_le_pow_right (by omega : 0 < t) (Nat.le_add_left 19 w)).trans big))
  refine ⟨k-j,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (pow_pos hp.pos j)
    rw [←pow_add,Nat.sub_add_cancel le]
    rw [pow_add] at big
    exact (Nat.mul_le_mul_left _ small).trans big
  · by_contra rem
    apply bad
    apply Approx.from_line f hp prec ((pow_dvd_pow _ le).trans d) qp rem
    rw [Nat.add_sub_of_le le]
    exact raw

theorem clean_sites (f : Family n C T) (ps : PrimeSet U n M)
    (tp : 2 ≤ t) (hm : M^2 ≤ t) (dn : D ≠ 0)
    (tiny : |D| < (t:ℤ)^(w*40))
    (good : ∀ p ∈ U, Accurate T p t (w+19) A D) :
    ∃ V : Finset ℕ, V ⊆ U ∧ U.card ≤ V.card + 40 ∧
      Fits T (ratio (Square A) (D^2)) V t := by
  classical
  let ok := fun p => Approx T (ratio (Square A) (D^2)) p t
  let V := U.filter ok
  let Z := U.filter fun p => ¬ok p
  have short : Z.card < 40 := by
    by_contra! z
    apply dn
    apply forced (ps.subset (filter_subset (fun p => ¬ok p) U)) z
      (by omega : 0 < t) _ tiny
    intro p hp
    obtain ⟨pu,no⟩ := mem_filter.mp hp
    exact bad_factor f tp hm (ps p pu).1 (ps p pu).2.1 (good p pu) no
  have sum : V.card + Z.card = U.card := card_filter_add_card_filter_not ..
  exact ⟨V,filter_subset ..,by omega,fun p hp => (mem_filter.mp hp).2⟩

theorem Common.finish (c : Common T n t S L)
    (h : Low X t) (fit : ∀ G ∈ c.sets, ∀ _u : Slice T n t G L,
      ∃ p ∈ G, Approx T X p t) : Winner T S t := by
  obtain ⟨U,sub,len,good⟩ := c.choose_sites (fun p => Approx T X p t) fit
  have := c.many
  exact ⟨U,X,sub,by omega,h,good⟩

theorem Common.finish_line (c : Common T n t S L)
    (f : Family n C T) (ps : PrimeSet S n M)
    (tp : 2 ≤ t) (hm : M^2 ≤ t) (dn : D ≠ 0)
    (low : Low (ratio (Square A) (D^2)) t)
    (tiny : |D| < (t:ℤ)^(w*40))
    (fit : ∀ G ∈ c.sets, ∀ _u : Slice T n t G L,
      ∃ p ∈ G, Accurate T p t (w+19) A D) :
    Winner T S t := by
  obtain ⟨U,sub,len,good⟩ := c.choose_sites (fun p => Accurate T p t (w+19) A D) fit
  obtain ⟨V,vu,card,ok⟩ := clean_sites f (ps.subset sub) tp hm dn tiny good
  have := c.many
  exact ⟨V,_,vu.trans sub,by omega,low,ok⟩

#print axioms matching_power
#print axioms bad_factor
#print axioms clean_sites
#print axioms Common.finish_line

end ThreeCubesResearch.MeshSharp
