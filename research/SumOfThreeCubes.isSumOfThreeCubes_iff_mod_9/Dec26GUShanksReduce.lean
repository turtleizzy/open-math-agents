import Dec26GUShanksRows

/-! The recurrence at small moduli. -/
namespace ThreeCubesResearch.GUShanks
open GURec

section
variable {K : Type*} [CommRing K] {p : State K}

private theorem fixed (ha : p.a=1) (hb : p.b=1) (j : ℕ) :
    (p.go j).a=1 ∧ (p.go j).b=1 := by
  induction j with
  | zero => exact ⟨ha,hb⟩
  | succ j ih => simp [State.go,State.next,ih]

private theorem periodic {m : ℕ} (h : p.go m=p) (j : ℕ) : p.go (m*j)=p := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,State.go_add,ih,h]

theorem bad_ones (v : p.Valid) (hz : p.a*p.b=0) (j : ℕ)
    (ex : (p.go j).x=1) (ey : (p.go j).y=1) : p.x=1 ∧ p.y=1 := by
  induction j generalizing p with
  | zero => exact ⟨ex,ey⟩
  | succ j ih =>
    rw [State.go_shift] at ex ey
    obtain ⟨(hx : p.y=1),hy⟩ := ih v.step (State.zero_step hz) ex ey
    refine ⟨?_,hx⟩
    simpa [hx,hy,hz] using v.exchange

end

private def two : State (ZMod 2) := ⟨1,1,1,0,1⟩
private def three : State (ZMod 3) := ⟨1,1,1,2,2⟩

private theorem cyc₂ : two.go 3=two := by apply State.ext <;> decide
private theorem cyc₃ : three.go 8=three := by apply State.ext <;> decide
private theorem end₃ : three.go 6=⟨1,1,2,1,2⟩ := by apply State.ext <;> decide

variable {n d w R L : ℤ} {j : ℕ} {p : State ℤ}

theorem Row.bad {m : ℕ} (o : Row n d w j p R L) (hz : (n:ZMod m)*(n*d^3)=0)
    (hw : (w:ZMod m)=1) : (p.x:ZMod m)=1 ∧ (p.y:ZMod m)=1 := by
  have a : (State.reduce m p).a*(State.reduce m p).b=0 := by
    simpa [State.reduce,o.first,o.second] using hz
  have q := State.zero_go a (depth j)
  rw [← State.reduce_go] at q
  apply bad_ones (State.reduce_valid o.tall.valid m) a (depth j)
  · rw [← State.reduce_go]
    simp only [State.reduce] at q ⊢
    rw [o.terminal_x]
    push_cast
    rw [hw,q,one_pow,add_zero]
  rw [← State.reduce_go]
  simpa [State.reduce,o.terminal_y] using hw

theorem Row.good₂ (o : Row n d 4 j p R L) (hn : (n:ZMod 2)=1) (hd : (d:ZMod 2)=1) :
    (p.x:ZMod 2)=1 ∧ (R:ZMod 2)=1 := by
  have a : (State.reduce 2 p).a=1 := by simp [State.reduce,o.first,hn]
  have b : (State.reduce 2 p).b=1 := by simp [State.reduce,o.second,hn,hd]
  have e : two.go (depth j)=two := by
    rw [show depth j=3*(8*j+2) by unfold depth; omega,periodic cyc₂]
  have c := fixed a b (depth j)
  rw [←State.reduce_go] at c
  have r : State.reduce 2 p=two := by
    apply State.go_cancel (State.reduce_valid o.tall.valid 2) (by unfold State.Valid; decide)
      (by simp [a,b]) (depth j)
    rw [e,←State.reduce_go]
    have ht := o.terminal_l rfl
    refine State.ext c.1 c.2 ?_ ?_ ?_
    · simp only [State.reduce] at c ⊢
      rw [o.terminal_x]
      push_cast
      rw [c.1,c.2]
      decide
    · simp only [State.reduce,o.terminal_y]
      decide
    change ((p.go (depth j)).l:ZMod 2)=1
    exact_mod_cast ((ZMod.intCast_eq_intCast_iff ..).mpr (show
      (p.go (depth j)).l ≡ 1 [ZMOD (↑(2:ℕ):ℤ)] from ht) :
        ((p.go (depth j)).l:ZMod 2)=(↑(1:ℤ):ZMod 2))
  have ex : (p.x:ZMod 2)=1 := congrArg State.x r
  have ey : (p.y:ZMod 2)=0 := congrArg State.y r
  have el : (p.l:ZMod 2)=1 := congrArg State.l r
  have h := congrArg (fun a : ℤ => (a:ZMod 2)) o.trace
  refine ⟨ex,?_⟩
  simpa [hn,hd,ex,ey,el] using h

theorem Row.good₃ (o : Row n d w j p R L) (hn : (n:ZMod 3)=1) (hd : (d:ZMod 3)=1)
    (hw : (w:ZMod 3)=1) : (p.x:ZMod 3)=1 ∧ (R:ZMod 3)=1 := by
  have a : (State.reduce 3 p).a=1 := by simp [State.reduce,o.first,hn]
  have b : (State.reduce 3 p).b=1 := by simp [State.reduce,o.second,hn,hd]
  have e : three.go (depth j)=⟨1,1,2,1,2⟩ := by
    rw [show depth j=8*(3*j)+6 by unfold depth; omega,State.go_add,periodic cyc₃,end₃]
  have c := fixed a b (depth j)
  rw [←State.reduce_go] at c
  have r : State.reduce 3 p=three := by
    apply State.go_cancel (State.reduce_valid o.tall.valid 3) (by unfold State.Valid; decide)
      (by simp [a,b]) (depth j)
    rw [e,←State.reduce_go]
    have ex : (State.reduce 3 (p.go (depth j))).x=2 := by
      simp only [State.reduce] at c ⊢
      rw [o.terminal_x]
      push_cast
      rw [hw,c.1,c.2]
      decide
    have ey : (State.reduce 3 (p.go (depth j))).y=1 := by
      simpa [State.reduce,o.terminal_y] using hw
    refine State.ext c.1 c.2 ex ey ?_
    have v := State.reduce_valid (o.tall.valid.travel (depth j)) 3
    unfold State.Valid at v
    rw [ex,ey,c.1,c.2] at v
    exact (show ∀ l : ZMod 3, l*2*1=1*2^3+1^3+1*1 → l=2 by decide) _ v
  have ex : (p.x:ZMod 3)=1 := congrArg State.x r
  have ey : (p.y:ZMod 3)=2 := congrArg State.y r
  have h := congrArg (fun a : ℤ => (a:ZMod 3)) o.exchange
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,hn,ex,ey] at h
  exact ⟨ex,(show ∀ y : ZMod 3, y*2=1^3+1 → y=1 by decide) _ h⟩

#print axioms Row.bad
#print axioms Row.good₂
#print axioms Row.good₃
end ThreeCubesResearch.GUShanks
