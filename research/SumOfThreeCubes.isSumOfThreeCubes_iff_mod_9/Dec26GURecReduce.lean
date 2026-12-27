import Dec26GURecRows

/-! Recover prescribed signs along the backward recurrence also at
primes dividing the coefficients. -/
namespace ThreeCubesResearch.GURec.State

section Bad

variable {R : Type*} [CommRing R] {p : State R} {e : R}

theorem zero_step (h : p.a*p.b=0) : p.next.a*p.next.b=0 := by
  change p.a*p.b*_ = 0
  rw [h,zero_mul]

theorem zero_go (h : p.a*p.b=0) (k : ℕ) : (p.go k).a*(p.go k).b=0 := by
  induction k with
  | zero => exact h
  | succ k ih => exact zero_step ih

private theorem three (h : p.Valid) (hz : p.a*p.b=0) (he : e=1 ∨ e= -1)
    (l : p.next.next.y=e) (r : p.next.next.next.y=e) : p.x=e ∧ p.y=e := by
  have a := h.exchange
  have b := h.step.exchange
  have c := h.step.step.exchange
  rw [hz,add_zero] at a
  rw [zero_step hz,add_zero,l] at b
  rw [zero_step (zero_step hz),add_zero,r,l] at c
  change p.y*e=p.next.y^3 at b
  change p.next.y*e=e^3 at c
  have d : p.next.y=1 := by rcases he with rfl|rfl  <;> first | linear_combination c | linear_combination -c
  rw [d] at b
  have f : p.y=e := by rcases he with rfl|rfl  <;> first | linear_combination b | linear_combination -b
  rw [d,f] at a
  exact ⟨by rcases he with rfl|rfl <;> linear_combination a,f⟩

theorem signs (h : p.Valid) (hz : p.a*p.b=0) (he : e=1 ∨ e= -1) (k : ℕ)
    (l : (p.go (3*k)).x=e) (r : (p.go (3*k)).y=e) : p.x=e ∧ p.y=e := by
  induction k with
  | zero => exact ⟨l,r⟩
  | succ k ih =>
    rw [Nat.mul_succ,go_add] at l r
    obtain ⟨a,b⟩ := three (h.travel (3*k)) (zero_go hz _) he l r
    exact ih a b

end Bad

def reduce (N : ℕ) (p : State ℤ) : State (ZMod N) := ⟨p.a,p.b,p.x,p.y,p.l⟩

theorem reduce_valid {p : State ℤ} (h : p.Valid) (N : ℕ) : (reduce N p).Valid := by
  have e := congrArg (fun i : ℤ => (i : ZMod N)) (show p.l*p.x*p.y=p.b*p.x^3+p.y^3+p.a*p.b from h)
  simpa [reduce,Valid] using e

theorem reduce_go (N : ℕ) (p : State ℤ) (k : ℕ) :
    reduce N (p.go k)=(reduce N p).go k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [go,go,←ih]
    simp [next,reduce]

theorem bad_signs (N : ℕ) {p : State ℤ} {e : ℤ} (h : p.Valid) (hz : (N:ℤ)∣p.a*p.b)
    (he : e=1 ∨ e= -1) (k : ℕ) (l : (p.go (3*k)).x=e) (r : (p.go (3*k)).y=e) :
    p.x ≡ e [ZMOD (N:ℤ)] ∧ p.y ≡ e [ZMOD (N:ℤ)] := by
  have z : (reduce N p).a*(reduce N p).b=0 := by
    dsimp [reduce]
    rw [←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hz
  have ec : (e:ZMod N)=1 ∨ (e:ZMod N)= -1 := by rcases he with rfl|rfl <;> simp
  have w := signs (reduce_valid h N) z ec k
  rw [←reduce_go] at w
  have rr := w (by simp [reduce,l]) (by simp [reduce,r])
  exact ⟨(ZMod.intCast_eq_intCast_iff ..).mp rr.1,(ZMod.intCast_eq_intCast_iff ..).mp rr.2⟩

#print axioms bad_signs
end ThreeCubesResearch.GURec.State
