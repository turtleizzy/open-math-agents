import Dec30CBSupplyRate
import Dec30CBNextConic

/-! Two simultaneous switches and an infinite family of squarefree levels with the full grid. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Supply

open NumberField CubeDetect
open scoped Classical

set_option maxHeartbeats 2500000

section Couple

variable {p k L : ℕ} {a b : Atom} {T : List Atom}

def red : Atom := ⟨1,2,by decide⟩
def blue : Atom := ⟨5,3,by decide⟩

theorem switches [Fact p.Prime] {r : ZMod p} (g : Base L p) (e : p=3*k+1)
    (j : r^2=6) (i : UnitAt p a) (h : IsCoprime a.x a.y) :
    Tune.Switch k r a.x a.y ↔ ¬Split L a p := by
  obtain ⟨x,y⟩ := both j i
  rw [split_iff g j i]
  refine ⟨fun t f => t.different (fail e j f x y),fun t => ⟨h,?_,?_,fun f => t (same e j f y)⟩⟩
  · simpa [mul_comm] using x
  simpa [mul_comm] using y

theorem unit_of_switch [Fact p.Prime] {r : ZMod p} (j : r^2=6)
    (d : Tune.Switch k r a.x a.y) : UnitAt p a := by
  have E : (a.norm:ZMod p)=(a.x+r*a.y)*(a.x-r*a.y) := by
    unfold Atom.norm
    push_cast
    linear_combination (a.y:ZMod p)^2*j
  exact E.trans_ne (mul_ne_zero d.plus d.minus)

theorem couple (g : Gate L T a p) (b₀ : UnitAt p b) (n : ¬Split L b p)
    (i : 3∣L) : Gate L (a*b::T) a p ∨ Gate L (a*(b*b)::T) a p := by
  obtain ⟨f,j,h,z⟩ := g
  have : Fact p.Prime := ⟨f.2.1⟩
  obtain ⟨r,e,-⟩ := f.2.2.2
  have a₀ := j a (by simp)
  obtain ⟨u,v,l,m,w,x⟩ := AP.residue (i.trans f.2.2.1)
    (Atom.ev_nonzero e a₀) (Atom.ev_nonzero e b₀)
  rw [split_iff f e a₀,l] at h
  rw [split_iff f e b₀,m] at n
  have t : 3∣u+v ∨ 3∣u+2*v := by
    have i : u%3=1 ∨ u%3=2 := by omega
    have j : v%3=1 ∨ v%3=2 := by omega
    rcases i with i|i <;> rcases j with j|j <;> omega
  rw [←l,←split_iff f e a₀] at h
  have s {c : Atom} (q : UnitAt p c) (t : Split L c p) : Gate L (c::T) a p := by
    refine ⟨f,?_,h,?_⟩
    · intro x l
      rcases List.mem_cons.mp l with rfl|l
      · exact a₀
      rcases List.mem_cons.mp l with rfl|l
      · exact q
      exact j _ (List.mem_cons_of_mem _ l)
    simpa using And.intro t z
  rcases t with t|t
  · left
    apply s (a₀.mul b₀)
    rw [split_iff f e (a₀.mul b₀),Atom.ev_mul e,w]
    exact t
  right
  apply s (a₀.mul (b₀.mul b₀))
  rw [split_iff f e (a₀.mul (b₀.mul b₀)),Atom.ev_mul e,Atom.ev_mul e,←pow_two,x]
  exact t

theorem separate (g : Gate L T a p) (h : UnitAt p b)
    (i : Split L (a*b) p ∨ Split L (a*(b*b)) p) : ¬Split L b p := by
  obtain ⟨f,j,l,z⟩ := g
  intro v
  have : Fact p.Prime := ⟨f.2.1⟩
  have r : Gate L (b::T) a p := by
    refine ⟨f,?_,l,?_⟩
    · simp [Clean] at *
      exact ⟨j.1,h,j.2⟩
    simpa using And.intro v z
  exact i.elim r.shorten.2.1.2.2.1 r.shorten.2.2.2.2.1

#print axioms switches
#print axioms couple
#print axioms separate

end Couple

section Chosen

variable {p q L : ℕ} {a b : Atom} {T : List Atom}

def Match (L : ℕ) (T : List Atom) (a b : Atom) (p : ℕ) : Prop :=
  Gate L T a p ∧ UnitAt p b ∧ ¬Split L b p

theorem Match.repeat (g : Match L T a b p) (h : 0<L) (d : 6∣L) :
    ∃ D : ℕ → Prop, ∃ w : ℝ, 1/(9*(L.totient:ℝ)*3^(T.length+1)) ≤ w ∧
      Rate D w ∧ D p ∧ ∀ q, D q → Match L T a b q := by
  have v := couple g.1 g.2.1 g.2.2 ((show 3∣6 by decide).trans d)
  obtain ⟨z,g,i⟩ : ∃ z : Atom, Gate L (z::T) a p ∧ (z=a*b ∨ z=a*(b*b)) :=
    v.elim (fun t => ⟨_,t,Or.inl rfl⟩) (fun t => ⟨_,t,Or.inr rfl⟩)
  obtain ⟨w,m,k⟩ := progress h d (z::T)
  refine ⟨_,w,m,k _ _ g,g,?_⟩
  intro q j
  have bq : UnitAt q b := by
    have u := j.2.1 z (by simp)
    unfold UnitAt at *
    rcases i with rfl|rfl
    · rw [Atom.norm_mul,Int.cast_mul] at u
      exact right_ne_zero_of_mul u
    rw [Atom.norm_mul,Atom.norm_mul,Int.cast_mul,Int.cast_mul] at u
    exact right_ne_zero_of_mul (right_ne_zero_of_mul u)
  exact ⟨j.shorten.1,bq,separate j.shorten.1 bq
    (i.elim (fun t => .inl (j.2.2.2 _ (by simp [t]))) (fun t => .inr (j.2.2.2 _ (by simp [t]))))⟩

theorem of_chosen (h : Tune.Chosen p) (f : 6<p) (i : L∣p-1) : Match L [] red blue p := by
  obtain ⟨hp,k,z,r,e,t,j,l⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have g : Base L p := by
    obtain ⟨a,q⟩ := t
    exact ⟨f,hp,i,r,e,⟨a,by rw [q];push_cast;ring⟩,⟨1,by simp⟩⟩
  have rn := unit_of_switch (a:=red) e j
  have bn := unit_of_switch (a:=blue) e l
  exact ⟨⟨g,by simpa [Clean] using rn,(switches g z e rn j.cop).mp j,by simp⟩,
    bn,(switches g z e bn l.cop).mp l⟩

theorem chosen (g : Match L T red blue p) (d : 6∣L) : Tune.Chosen p := by
  obtain ⟨⟨b,i,v,-⟩,j,l⟩ := g
  obtain ⟨hp,t,r,e,⟨a,q⟩,-⟩ := b.2
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,h⟩ := ((show 3∣6 by decide).trans d).trans t
  have z : p=3*k+1 := by have := hp.one_le;omega
  exact ⟨hp,k,z,r,e,⟨a,by rw [q];push_cast;ring⟩,
    (switches b z e (i red (by simp)) ⟨1,0,by decide⟩).mpr v,
    (switches b z e j ⟨-1,2,by decide⟩).mpr l⟩

local instance prime937 : Fact (Nat.Prime 937) := ⟨by norm_num⟩

theorem example937 : Tune.Chosen 937 :=
  ⟨prime937.out,312,by decide,453,by decide,⟨32,by decide⟩,
    ⟨⟨1,0,by decide⟩,by decide,by decide,by decide +kernel⟩,
    ⟨⟨-1,2,by decide⟩,by decide,by decide,by decide +kernel⟩⟩

theorem chosen_primes :
    ∃ D : ℕ → Prop, ∃ w : ℝ, 1/648 ≤ w ∧ Rate D w ∧ {p| D p}.Infinite ∧
      ∀ p, D p → 72∣p-1 ∧ Tune.Chosen p := by
  obtain ⟨D,w,z,g,-,j⟩ := (of_chosen example937 (by decide) (by decide : 72∣937-1)).repeat
    (by decide) (by decide)
  rw [show Nat.totient 72=24 by decide +kernel] at z
  norm_num at z
  refine ⟨D,w,by linarith,g,infinite g (by linarith),fun p t => ?_⟩
  exact ⟨(j p t).1.1.2.2.1,chosen (j p t) (by decide)⟩

#print axioms Match.repeat
#print axioms example937
#print axioms chosen_primes

end Chosen

section Grid

open NX.Toric NX.Toric.Six

variable {p : ℕ}

theorem squarefree : Squarefree (10005:ℕ) := by
  rw [show (10005:ℕ)=(3*5)*(23*29) by decide,Nat.squarefree_mul (by decide),
    Nat.squarefree_mul (by decide),Nat.squarefree_mul (by decide)]
  exact ⟨⟨Nat.prime_three.squarefree,(by norm_num : Nat.Prime 5).squarefree⟩,
    (by norm_num : Nat.Prime 23).squarefree,(by norm_num : Nat.Prime 29).squarefree⟩

theorem recover (h : Tune.Chosen p) (v : 72∣p-1) :
    let n : ℤ := 10005*p
    Squarefree (10005*p) ∧ n%27=15 ∧ n%8=5 ∧
    (∃ a b c d, Mixed n a b c d ∧ 2*d+c=0 ∧ Full (3*n) a b c d) ∧
    (∀ a b c d, Mixed n a b c d → 2*d+c=0 → ¬Trivial a c) ∧
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  intro n
  have j : p.Prime := by obtain ⟨j,-⟩ := h;exact j
  have z : 72 < p := by have := j.one_lt;omega
  have i (q : ℕ) (e : 0<q) (u : q≤72) : p.Coprime q :=
    j.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt e (u.trans_lt z))
  have c : p.Coprime 667 := by
    rw [show 667=23*29 by decide]
    exact (i _ (by decide) (by decide)).mul_right (i _ (by decide) (by decide))
  have b : Nat.Coprime 10005 p := by
    rw [show 10005=15*667 by decide]
    exact ((i _ (by decide) (by decide)).mul_right c).symm
  let m := -5*(p:ℤ)
  have u : IsCoprime m 667 :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [m,Int.natAbs_mul] using
      (show Nat.Coprime 5 667 by decide).mul_left c)
  have e : m%9=4 := by unfold m;omega
  have a : Tune.Allowed p m.natAbs := by
    intro q k r
    rw [show m.natAbs=5*p by simp [m,Int.natAbs_mul]] at r
    rcases k.dvd_mul.mp r with l|l
    · right
      rw [(Nat.prime_dvd_prime_iff_eq k (by norm_num : Nat.Prime 5)).mp l]
      unfold Classes;decide
    exact .inl ((Nat.prime_dvd_prime_iff_eq k j).mp l)
  have t := h.seed (dvd_mul_left (p:ℤ) (-5)) u a e
  have y : n= -(3*(667*m)) := by unfold n m;ring
  have r : n%8=5 := by unfold n;omega
  refine ⟨(Nat.squarefree_mul b).mpr ⟨squarefree,j.squarefree⟩,by unfold n;omega,r,?_,
    fun _ _ _ _ f => Extract.no_conic (.inr r) f.row f.pr f.dn,t.grid (by omega) (.inr y)⟩
  obtain ⟨a,b,c,d,f,l,q⟩ := t
  rw [y]
  rw [←scale_one] at q ⊢
  exact ⟨_,_,_,_,f.minus,by omega,by rw [mul_neg];exact (q.tripled (dvd_mul_right _ _)).minus⟩

theorem squarefree_levels :
    ∃ D : ℕ → Prop, ∃ w : ℝ, 1/648≤w ∧ Rate D w ∧ {p| D p}.Infinite ∧
      ∀ p, D p →
      let n : ℤ := 10005*p
      Nat.Prime p ∧ 72∣p-1 ∧ Squarefree (10005*p) ∧ n%27=15 ∧ n%8=5 ∧
      (∃ a b c d, Mixed n a b c d ∧ 2*d+c=0 ∧ Full (3*n) a b c d) ∧
      (∀ a b c d, Mixed n a b c d → 2*d+c=0 → ¬Trivial a c) ∧
      Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
        Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨D,w,z,g,k,t⟩ := chosen_primes
  refine ⟨D,w,z,g,k,fun p v => ?_⟩
  obtain ⟨l,h⟩ := t p v
  exact ⟨by obtain ⟨j,-⟩ := h;exact j,l,recover h l⟩

#print axioms recover
#print axioms squarefree_levels

end Grid

end ThreeCubesResearch.Bridge.Supply
end
