import Dec26GUShanksTerminal

/-! Arbitrarily large integral cyclic cubics with prescribed residues on the coefficients. -/
namespace ThreeCubesResearch.GUShanks
open GURec

section
variable {K : Type*} [CommRing K] {p q : State K}

private theorem coeff (ea : p.a=q.a) (eb : p.b=q.b) (k : ℕ) :
    (p.go k).a=(q.go k).a ∧ (p.go k).b=(q.go k).b := by
  induction k with
  | zero => exact ⟨ea,eb⟩
  | succ k ih => simp [State.go,State.next,ih]

private theorem restart (h : p.Valid) (x : p.x=1) (y : p.y=1) :
    p.next.x=1 ∧ p.next.y=1+p.next.a ∧ p.next.l=p.next.b+(1+p.next.a)^2 := by
  unfold State.Valid at h
  rw [x,y] at h
  have hl : p.l=p.b+1+p.a*p.b := by simpa using h
  dsimp [State.next]
  rw [hl,x,y]
  exact ⟨rfl,by ring,by ring⟩

private theorem meet {n d : K} {k : ℕ} (h : p.Valid) (ea : p.a=n) (eb : p.b=n*d^3)
    (u : IsUnit (n*(n*d^3))) (sx : (p.go k).x=1) (sy : (p.go k).y=1)
    (ret : (init n d).go (k+1)=init n d) : p=init n d := by
  have e := coeff (q:=init n d) ea eb (k+1)
  rw [ret,State.go] at e
  obtain ⟨x,y,l⟩ := restart (h.travel k) sx sy
  rw [e.1] at y l
  rw [e.2] at l
  apply State.go_cancel h (init_valid _ _) (by rw [ea,eb];exact u) (k+1)
  rw [ret,State.go]
  exact State.ext e.1 e.2 x y l

end

structure Orbit (n d R L : ℤ) (p : State ℤ) (k M : ℕ) : Prop where
  multiplier : 3≤d
  tall : Tall p
  first : p.a=n
  second : p.b=n*d^3
  terminal : (p.go (3*k+2)).x=1
  last : (p.go (3*k+2)).y ≡ 1 [ZMOD (M:ℤ)]
  large : 3*|n*d^3|<p.x
  level : L*R*p.x=d^3*R^3+p.x^3+n
  exchange : R*p.y=p.x^3+n
  trace : n*d^3*R=p.l*p.x-p.y^2
  pair : IsCoprime R p.x
  left : IsCoprime R n
  square : p.x^2<R

variable {n d r R L : ℤ} {M N k : ℕ} {p : State ℤ}

theorem Orbit.last_pair (o : Orbit n d R L p k M) (u : N∣M) :
    ((State.reduce N p).go (3*k+2)).x=1 ∧ ((State.reduce N p).go (3*k+2)).y=1 := by
  rw [←State.reduce_go]
  have ee := o.last.of_dvd (show (N:ℤ)∣M by exact_mod_cast u)
  refine ⟨by simp [State.reduce,o.terminal],?_⟩
  have e := (ZMod.intCast_eq_intCast_iff _ _ N).mpr ee
  simpa [State.reduce] using e

theorem Orbit.bad (o : Orbit n d R L p k M) (u : N∣M) (h : (n:ZMod N)*(n*d^3)=0) :
    (p.x:ZMod N)=1 ∧ (p.y:ZMod N)=1 := by
  obtain ⟨sx,sy⟩ := o.last_pair u
  exact bad_ones (State.reduce_valid o.tall.valid N)
    (by simpa [State.reduce,o.first,o.second] using h) _ sx sy

theorem Orbit.good (o : Orbit n d R L p k M) (u : N∣M)
    (unit : IsUnit ((n:ZMod N)*(n*d^3))) (ret : (init (n:ZMod N) d).go (3*(k+1))=init (n:ZMod N) d) :
    (p.x:ZMod N)=1 ∧ (R:ZMod N)=1 := by
  obtain ⟨sx,sy⟩ := o.last_pair u
  rw [show 3*(k+1)=3*k+2+1 by omega] at ret
  have eq := meet (State.reduce_valid o.tall.valid N) (by simp [State.reduce,o.first])
    (by simp [State.reduce,o.second]) unit sx sy ret
  have hx : (p.x:ZMod N)=1 := congrArg State.x eq
  have hy : (p.y:ZMod N)=1+n := congrArg State.y eq
  have hl : (p.l:ZMod N)=n*d^3+(1+n)^2 := congrArg State.l eq
  have he := congrArg (fun t : ℤ => (t:ZMod N)) o.trace
  push_cast at he
  refine ⟨hx,(isUnit_of_mul_isUnit_right unit).mul_left_cancel ?_⟩
  rw [he,hx,hy,hl]
  ring

theorem orbit (hm : M≠0) (hn : n≠0) (u : N∣M)
    (unit : IsUnit ((n:ZMod N)*(n*r^3))) (H : ℤ) :
    ∃ (d R L : ℤ) (p : State ℤ) (k : ℕ), H<d ∧ d ≡ r [ZMOD (M:ℤ)] ∧
      Orbit n d R L p k M ∧ (p.x:ZMod N)=1 ∧ (R:ZMod N)=1 := by
  let : NeZero N := ⟨ne_zero_of_dvd_ne_zero hm u⟩
  obtain ⟨j,hj,ret⟩ := State.returns (init_valid (n:ZMod N) r) unit 0
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨d,E,p,R,L,a,b,c,e,h,f,g,x,y,z,l,t,v,s,w,u'⟩ := deep_rows hm hn k r H
  have o : Orbit n d R L p k M := ⟨a,h,f,g,x,by rw [y];exact e,z,l,t,v,s,w,u'⟩
  have rd : (d:ZMod N)=r :=
    (ZMod.intCast_eq_intCast_iff ..).mpr (c.of_dvd (by exact_mod_cast u))
  exact ⟨d,R,L,p,k,b,c,o,o.good u (by rw [rd];exact unit) (by rw [rd];exact ret)⟩

#print axioms orbit
#print axioms Orbit.bad
end ThreeCubesResearch.GUShanks
