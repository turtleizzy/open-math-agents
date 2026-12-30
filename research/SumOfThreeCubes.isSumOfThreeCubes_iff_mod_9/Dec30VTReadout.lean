import Dec30VTPrivate

/-! A finite block of earlier tests can be extended by one further prime producing any binary word. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid WT Finset

set_option maxHeartbeats 1800000

variable {n A C : ℤ} {P : Test} (s : Seed n P) {f : ℕ → ℕ}
variable {p i j a L k t M : ℕ}

def TestAt (p j : ℕ) := ∃ u : ℤ, PellGrid.Cube p (u*(point s j).a) ∧
    PellGrid.Cube p (u*(point s j).c)

theorem reads [hp : Fact p.Prime] (y : (markAt s j:ZMod p)≠0) :
    TestAt s p j ↔ AP.Local p (markAt s j) := by
  constructor
  · rintro ⟨u,x,h⟩
    obtain ⟨z,e⟩ := Monitor.common_cube hp.out x h
    exact ⟨z,by unfold markAt;push_cast;exact e⟩
  rintro ⟨z,e⟩
  have b : ((point s j).c:ZMod p)≠0 := by
    intro r
    apply y
    simp [markAt,r]
  refine ⟨(point s j).c^2,⟨z,?_,?_⟩,_,b,?_⟩
  · intro v
    exact y (by rw [←e,v];simp)
  · rw [e,markAt,mul_comm]
  push_cast
  ring

theorem Private.not_clear (h : Private s a L) (y : i<L) : ¬Clear s (a+i) := by
  intro z
  have g := (point s (a+i)).mixed
  obtain ⟨x,w,u,r,_,q⟩ := g.row.ratio g.dn g.pr z
  have l : markAt s (a+i)=(x*u^2)^3 := by unfold markAt;rw [r,q];ring
  obtain ⟨p,_,v,_⟩ := h i y
  apply v
  rw [l]
  apply (AP.ord_mark p).cube
  intro b
  apply mark_ne s (a+i)
  rw [l,b];simp

def Window (f : ℕ → ℕ) (k t a M L : ℕ) :=
  0<M ∧ (∀ j : ℕ, Listens s f k t (a+M*j)) ∧ Private s a (M*(L+1))

theorem window (r : Monitor.Universal f) (h : Monitor.bound s≤f k) (t L : ℕ) :
    ∃ a M N : ℕ, 0<N ∧ ∀ j : ℕ, Window s f k t (a+N*j) M L := by
  obtain ⟨b,M,v,y⟩ := offer s r h t
  let G := fun c => ∀ j : ℕ, Listens s f k t (c+M*j)
  have g : ∃ a N : ℕ, 0<N ∧ ∀ j : ℕ, G (a+N*j) := by
    refine ⟨b,M,v,?_⟩
    intro j i
    rw [show b+M*j+M*i=b+M*(j+i) by ring]
    exact y _
  obtain ⟨a,N,u,w⟩ := many s g (M*(L+1))
  exact ⟨a,M,N,u,fun j => ⟨v,(w j).1,(w j).2⟩⟩

theorem Window.arbitrary (h : Window s f k t a M L) (D : ℕ → Prop) (B : ℕ) :
    ∃ p : ℕ, Monitor.Strong B p ∧ ∀ i : ℕ, i≤L →
      Listens s f k t (a+M*i) ∧ ¬Clear s (a+M*i) ∧
      (TestAt s p (a+M*i) ↔ D i) := by
  classical
  let c := fun j => if D (j/M) then (0:ZMod 3) else 1
  obtain ⟨p,v,y⟩ := Private.readout s h.2.2 c B
  let : Fact p.Prime := ⟨v.1⟩
  refine ⟨p,v,?_⟩
  intro i j
  have b : M*i<M*(L+1) := Nat.mul_lt_mul_of_pos_left (by omega) h.1
  obtain ⟨n,e⟩ := y _ b
  refine ⟨h.2.1 i,Private.not_clear s h.2.2 b,?_⟩
  rw [reads s n,e]
  simp [c,Nat.mul_div_cancel_left _ h.1]

private theorem natprod (f : ℕ → ℤ) (L : ℕ) : (∏ i ∈ range L, f i).natAbs =
    ∏ i ∈ range L, (f i).natAbs := by
  induction L with
  | zero => simp
  | succ L h => rw [prod_range_succ,prod_range_succ,Int.natAbs_mul,h]

theorem Private.independent (h : Private s a L) (e : ℕ → ℕ)
    (y : Cube (∏ i ∈ range L, markAt s (a+i)^e i)) :
    ∀ i : ℕ, i<L → 3 ∣ e i := by
  intro i l
  obtain ⟨p,_,w,b⟩ := h i l
  obtain ⟨x,r⟩ := y
  have g (j : ℕ) : 0<(markAt s (a+j)).natAbs :=
    Int.natAbs_pos.mpr (mark_ne s _)
  have z : x≠0 := by
    intro v
    have m := Finset.prod_ne_zero_iff.mpr (fun j (_ : j∈range L) =>
      pow_ne_zero (e j) (mark_ne s (a+j)))
    exact m (by rw [r,v];simp)
  have t := (AP.ord_mark p).cube z
  rw [←r,AP.ord,natprod,Nat.factorization_prod_apply
    (fun j _ => by rw [Int.natAbs_pow]; exact (pow_pos (g j) _).ne')] at t
  rw [sum_eq_single_of_mem i (mem_range.mpr l)] at t
  · rw [Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.cast_mul] at t
    exact (ZMod.natCast_eq_zero_iff _ 3).mp ((mul_eq_zero.mp t).resolve_right w)
  intro j u q
  rw [Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (b j (mem_range.mp u) (Ne.symm q)),smul_zero]

#print axioms window
#print axioms Window.arbitrary
#print axioms Private.independent

end ThreeCubesResearch.VT.Index
