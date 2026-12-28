import Dec28XSTriWindow

/-! Exact extraction in a finite window by depth ratio, and a binary
congruence necessary for every nonconstant row outside 12 modulo 27. -/
namespace ThreeCubesResearch.XS.Tri.Early

variable {n : ℤ} {x y z : Ternary} {j J r : ℕ}

theorem Window.initial (t : Window x y z n J r) (generic : ¬27∣n-12)
    (small : 2*|n|<3^(3*J)) (bound : 3*J≤2*r+1) :
    x.val J^3+y.val J^3+z.val J^3=n := by
  have := t.start
  have jr : J≤r := by omega
  have s := t.quiet jr le_rfl (fun j hj hr => by
    by_contra g
    exact generic (t.shift hj hr g).1)
  exact s.hit (t.good r jr le_rfl) small (by omega)

theorem Window.hit (t : Window x y z n J r)
    (small : 2*|n|<3^(3*J)) (bound : 9*J≤5*r+4) :
    ∃ j, J≤j ∧ j≤r ∧ x.val j^3+y.val j^3+z.val j^3=n := by
  have := t.start
  let K := max J (3*J-r-1)
  have a : J≤K := le_max_left _ _
  have b : K≤r := by dsimp [K]; omega
  have c : 3*K≤2*r+1 := by dsimp [K]; omega
  by_cases act : ∃ j, J≤j ∧ j<K ∧ x.step j≠0
  · obtain ⟨j,hj,l,g⟩ := act
    have s := (t.shift hj (by omega) g).2
    exact ⟨j+1,by omega,by omega,s.hit (t.good r (by omega) le_rfl)
      (small.trans_le (pow_le_pow_right₀ (by decide) (by omega))) (by omega)⟩
  · push Not at act
    exact ⟨J,le_rfl,by omega,(t.quiet a b act).hit (t.good K a b) small (by dsimp [K]; omega)⟩

def Binary (n : ℤ) (J r : ℕ) : Prop :=
  ∃ s z : ℤ, |s|<3^J ∧ 2*|z|<3^J ∧ (3:ℤ)^(2*r+1)∣4*n-s^3-4*z^3

theorem Same.rotate (s : Same x y z j J) : Same y z x j J :=
  ⟨s.2.1,s.2.2,s.1⟩

theorem Same.binary (s : Same x y z j J) (h : Good x y z n r j)
    (k : Good x y z n r (j+1)) (hn : 9∣n-3) (hj : 2≤j)
    (a : x.step j≠0) (b : y.step j= -x.step j) (c : z.step j=0) :
    Binary n J r := by
  obtain ⟨l,u,hu⟩ := h.exchange k hn hj a b c
  obtain ⟨v,hv⟩ := (pow_dvd_pow (3:ℤ) (by omega : 2*r+1≤j+(r+1))).trans (s.transfer h)
  rw [s.1,s.2.1] at hu
  refine ⟨x.val J+y.val J,z.val J,(abs_add_le _ _).trans_lt
    (by have := x.centered J; have := y.centered J; omega),z.centered J,?_⟩
  refine ⟨(x.val J+y.val J)*u^2-4*v,?_⟩
  rw [pow_succ _ (2*r),Nat.mul_comm 2 r,pow_mul] at hv ⊢
  linear_combination -4*hv+3*(x.val J+y.val J)*(x.val J-y.val J+3^r*u)*hu

theorem binary (hn : 9∣n-3) (generic : ¬27∣n-12) (hJ : 2≤J) (hr : 2≤r)
    (s : Strong n J (r+1)) : Six.Small n J ∨ Binary n J r := by
  obtain ⟨x,y,z,g⟩ := s
  by_cases active : Binary n J r
  · exact Or.inr active
  have fixed (j : ℕ) (hj : J≤j) : Same x y z j J := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨rfl,rfl,rfl⟩
    | succ i hi ih =>
      have a : Good x y z n r i := g i hi
      have b : Good x y z n r (i+1) := g (i+1) (by omega)
      have p := hJ.trans hi
      rcases a.ordinary b hn p hr with ⟨u,v⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
      · have f : x.step i=0 := by
          by_contra nz
          exact generic (a.common b hn p hr nz u v).1
        simp [Same,x.next i,y.next i,z.next i,u,v,f,ih.1,ih.2.1,ih.2.2]
      · exact (active (ih.binary a b hn p u v w)).elim
      · exact (active (ih.rotate.binary a.rotate b.rotate hn p u v w)).elim
      · exact (active (ih.rotate.rotate.binary a.rotate.rotate b.rotate.rotate hn p u v w)).elim
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt
    (|x.val J^3+y.val J^3+z.val J^3-n|) (by decide : (1:ℤ)<3)
  have k := (fixed (J+m) (by omega)).transfer (n:=n) (r:=r) (g _ (by omega))
  exact Or.inl ⟨_,_,_,x.centered J,y.centered J,z.centered J,
    sub_eq_zero.mp (Exchange.divisibility ((pow_dvd_pow (3:ℤ) (by omega : m≤J+m+(r+1))).trans k) hm)⟩

#print axioms Window.initial
#print axioms Window.hit
#print axioms binary
end ThreeCubesResearch.XS.Tri.Early
