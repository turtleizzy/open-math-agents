import Dec28XSValues

/-! Bounded merging preserves the three dyadic values. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset Filter
open scoped Classical

variable {S T L : Set ℕ} {R K t : ℕ} {ρ p : ℕ → ℕ} {w u v : ℕ → Label}

noncomputable def low (S : Set ℕ) (a : ℕ → ℤ) (J : ℕ) :=
  ∑ i∈slice S J, a i*2^i

theorem Moves.transport (m : Moves S ρ R) (a : ℕ → ℤ) (J : ℕ) :
    low S a J ≡ low (ρ '' S) (weighted S ρ R a) J [ZMOD (2:ℤ)^J] := by
  let A := slice (ρ '' S) J
  let B := slice S (J+R)
  let F := B.filter (fun j => ρ j∈A)
  have e (i : ℕ) (hi : i∈A) :
      children S ρ R i=F.filter (fun j => ρ j=i) := by
    apply m.fibers B _ (fun _ hj => (slice_mem.mp hj).2) i hi
    intro k hk j hj
    obtain ⟨l,_⟩ := slice_mem.mp hk
    obtain ⟨sj,f⟩ := m.mem.mp hj
    have := m.span j sj
    exact slice_mem.mpr ⟨by omega,sj⟩
  have eq : low (ρ '' S) (weighted S ρ R a) J=∑ j∈F, a j*2^j := by
    rw [←sum_fiberwise_of_maps_to (g:=ρ) (t:=A) (fun _ hj => (mem_filter.mp hj).2)]
    apply sum_congr rfl
    intro i hi
    rw [weighted,sum_mul,←e i hi]
    apply sum_congr rfl
    intro j hj
    obtain ⟨sj,f⟩ := m.mem.mp hj
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel (by rw [←f]; exact m.le _ sj)]
  have sub : slice S J ⊆ F := by
    intro j hj
    obtain ⟨l,s⟩ := slice_mem.mp hj
    exact mem_filter.mpr ⟨slice_mem.mpr ⟨by omega,s⟩,
      slice_mem.mpr ⟨(m.le _ s).trans_lt l,j,s,rfl⟩⟩
  rw [eq,low,Int.modEq_iff_dvd,←sum_sdiff_eq_sub sub]
  apply dvd_sum
  intro j hj
  obtain ⟨jf,miss⟩ := mem_sdiff.mp hj
  have sj := (slice_mem.mp (mem_filter.mp jf).1).2
  have le : J≤j := by
    by_contra! h
    exact miss (slice_mem.mpr ⟨h,sj⟩)
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ le) _

def Same (S : Set ℕ) (w : ℕ → Label) (T : Set ℕ) (u : ℕ → Label) : Prop :=
  ∀ J : ℕ, (low S (fun i => (w i).1) J ≡ low T (fun i => (u i).1) J [ZMOD (2:ℤ)^J]) ∧
    (low S (fun i => (w i).2.1) J ≡ low T (fun i => (u i).2.1) J [ZMOD (2:ℤ)^J]) ∧
    (low S (fun i => (w i).2.2) J ≡ low T (fun i => (u i).2.2) J [ZMOD (2:ℤ)^J])

theorem Same.refl (S : Set ℕ) (w : ℕ → Label) : Same S w S w :=
  fun _ => ⟨Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩

theorem Same.trans (h : Same S w T u) (k : Same T u L v) : Same S w L v :=
  fun J => ⟨(h J).1.trans (k J).1,(h J).2.1.trans (k J).2.1,(h J).2.2.trans (k J).2.2⟩

theorem Moves.same (m : Moves S ρ R) (w : ℕ → Label) :
    Same S w (ρ '' S) (merged S ρ R w) := fun J =>
  ⟨m.transport (fun i => (w i).1) J,m.transport (fun i => (w i).2.1) J,
    m.transport (fun i => (w i).2.2) J⟩

def Cofinal (S : Set ℕ) : Prop := ∀ M : ℕ, ∃ i≥M, i∈S

theorem Moves.cofinal (m : Moves S ρ R) (h : Cofinal S) : Cofinal (ρ '' S) := by
  intro M
  obtain ⟨i,hi,si⟩ := h (M+R)
  have := m.span _ si
  exact ⟨ρ i,by omega,i,si,rfl⟩

theorem progress (q : Quota S p K) (pa : Palette S w) (co : Cofinal S) (t : ℕ) :
    ∃ (T : Set ℕ) (u : ℕ → Label) (v : ℕ → ℕ),
      Quota T v K ∧ Palette T u ∧ Cofinal T ∧ Stage T u v t ∧ Same S w T u := by
  induction t with
  | zero => exact ⟨S,w,p,q,pa,co,Eventually.of_forall (fun _ _ => Or.inr (Nat.zero_le _)),
      Same.refl S w⟩
  | succ t ih =>
    obtain ⟨T,u,v,b,a,c,s,e⟩ := ih
    obtain ⟨B,hB⟩ := a.radius
    obtain ⟨R,m⟩ := gather_moves b.bounded u B
    exact ⟨_,_,_,b.total m,a.merged _ _,m.cofinal c,s.next b m hB,e.trans (m.same u)⟩

theorem rich_tail (b : Bounded S) (pa : Palette S w) (co : Cofinal S) :
    ∃ (T : Set ℕ) (u : ℕ → Label) (M : ℕ), Bounded T ∧ Palette T u ∧ Cofinal T ∧
      (∀ i≥M, i∈T → Rich T u (u i)) ∧ Same S w T u := by
  obtain ⟨K,q⟩ := b.quota
  obtain ⟨T,u,v,a,c,d,s,e⟩ := progress q pa co (K+1)
  have z : ∀ᶠ i : ℕ in atTop, i∈T → Rich T u (u i) := by
    filter_upwards [a.limit,s] with i hi ri si
    exact (ri si).resolve_right (by have := hi si; omega)
  obtain ⟨M,hM⟩ := eventually_atTop.mp z
  exact ⟨T,u,M,a.bounded,c,d,hM,e⟩

#print axioms rich_tail
end ThreeCubesResearch.XS.Sparse
