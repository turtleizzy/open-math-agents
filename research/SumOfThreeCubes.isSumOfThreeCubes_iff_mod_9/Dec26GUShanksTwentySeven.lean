import Dec26GUShanksReduce

/-! At three the last nonzero coefficients determine the first two entries. -/
namespace ThreeCubesResearch.GUShanks
open GURec

private abbrev Z := ZMod 27
private def rev (t : Z × Z) : Z × Z := (t.1^3*t.2^8,t.1)
private def run (v : Z × Z) : ℕ → Z × Z
  | 0 => v
  | i+1 => rev (run v i)

private theorem add (v : Z × Z) (i j : ℕ) : run v (i+j)=run (run v i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,run,run,ih]

private theorem cycle (j : ℕ) : run (10,4) (24*j+5)=(7,1) := by
  have r : run (10,4) 12=(10,4) := by decide
  have loop : run (10,4) (24*j)=(10,4) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,add,ih,show (24:ℕ)=12+12 by decide,add,r,r]
  rw [add,loop]
  decide

private theorem reverse {p : State Z} (h : p.Valid) (z : p.a*p.b=0) (i : ℕ)
    (e : ((p.go i).x,(p.go i).y)=(10,4)) :
    (p.x,p.y)=run (10,4) i ∧ p.x^9=1 ∧ p.y^9=1 := by
  induction i generalizing p with
  | zero =>
    change (p.x,p.y)=(10,4) at e
    have ex : p.x=10 := congrArg Prod.fst e
    have ey : p.y=4 := congrArg Prod.snd e
    exact ⟨e,by rw [ex];decide,by rw [ey];decide⟩
  | succ i ih =>
    rw [State.go_shift] at e
    obtain ⟨hr,(hy : p.y^9=1),hw⟩ := ih h.step (State.zero_step z) e
    have ex : p.x=p.y^3*p.next.y^8 := by
      have hx := h.exchange
      rw [z,add_zero] at hx
      rw [←hx,mul_assoc,←pow_succ',hw,mul_one]
    refine ⟨?_,?_,hy⟩
    · rw [run,←hr,ex]
      rfl
    rw [ex,mul_pow,←pow_mul,Nat.mul_comm 3 9,pow_mul,hy,one_pow,one_mul,
      ←pow_mul,Nat.mul_comm 8 9,pow_mul,hw,one_pow]

variable {n d w R L : ℤ} {j : ℕ} {p : State ℤ}

private theorem next_zero (o : Row n d w j p R L) (hn : (3:ℤ)∣n) :
    (State.reduce 27 p.next).a*(State.reduce 27 p.next).b=0 := by
  simp only [State.reduce,State.next,o.first,o.second]
  rw [←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨t,rfl⟩ := hn
  exact ⟨9*t^5*d^9,by norm_num; ring⟩

theorem Row.last {x : ℤ} (o : Row n d w j p R L) (hn : (3:ℤ)∣n)
    (hw : w=1 ∧ x=1 ∨ w=4 ∧ x=7) :
    p.y ≡ x [ZMOD 27] ∧ p.next.y ≡ 1 [ZMOD 27] := by
  let k := 24*j+5
  let q := State.reduce 27 p.next
  have vz : q.a*q.b=0 := next_zero o hn
  have h : q.Valid := State.reduce_valid o.tall.valid.step _
  have e : q.go k=State.reduce 27 (p.go (depth j)) := by
    rw [show depth j=k+1 by unfold depth k; omega,State.go_shift p k,State.reduce_go]
  have hx : (q.go k).x=(w:Z)^3 := by
    have a := State.zero_go vz k
    rw [e] at a ⊢
    simp only [State.reduce] at a ⊢
    rw [o.terminal_x]
    push_cast
    rw [a,add_zero]
  have hy : (q.go k).y=(w:Z) := by rw [e]; simp [State.reduce,o.terminal_y]
  have res : q.x=(x:Z) ∧ q.y=1 := by
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply bad_ones h vz k
      · rw [hx];decide
      rw [hy];decide
    have t : ((q.go k).x,(q.go k).y)=(10,4) := by rw [hx,hy];decide
    have r := (reverse h vz k t).1
    rw [show run (10,4) k=(7,1) from cycle j] at r
    exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩
  exact ⟨(ZMod.intCast_eq_intCast_iff ..).mp (show (p.y:Z)=(x:Z) from res.1),
    (ZMod.intCast_eq_intCast_iff ..).mp
      (show (p.next.y:Z)=(↑(1:ℤ):Z) by rw [Int.cast_one]; exact res.2)⟩

#print axioms Row.last
end ThreeCubesResearch.GUShanks
