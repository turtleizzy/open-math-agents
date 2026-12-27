import QuadraticIntegralPairFibers
import Mathlib.Data.Fintype.Pigeonhole

/-! A reversible polynomial recurrence on reciprocal cubic rows. -/
namespace ThreeCubesResearch.GURec

@[ext] structure State (R : Type*) where
  a : R
  b : R
  x : R
  y : R
  l : R

namespace State

variable {R : Type*}

instance [Finite R] : Finite (State R) :=
  Finite.of_injective (fun p => (p.a,p.b,p.x,p.y,p.l)) (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact State.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

variable [CommRing R] (p : State R)

def Valid : Prop := p.l*p.x*p.y=p.b*p.x^3+p.y^3+p.a*p.b

def next : State R :=
  let z := p.l*p.y-p.b*p.x^2
  ⟨p.a*p.b,p.a*p.b*p.b,p.y,z,p.l*z-p.b*p.x*p.y^2⟩

def go : ℕ → State R
  | 0 => p
  | k+1 => (go k).next

theorem go_add (k j : ℕ) : p.go (k+j)=(p.go k).go j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,go,go,ih]

variable {p} {q : State R}

theorem Valid.exchange (h : p.Valid) : p.x*p.next.y=p.y^3+p.a*p.b := by
  unfold Valid at h
  dsimp [next]
  linear_combination h

theorem Valid.step (h : p.Valid) : p.next.Valid := by
  have rel := h.exchange
  unfold Valid
  dsimp [next] at rel ⊢
  linear_combination p.b*(p.x*(p.l*p.y-p.b*p.x^2)+p.a*p.b)*rel

theorem Valid.travel (h : p.Valid) (k : ℕ) : (p.go k).Valid := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.step

theorem Valid.left (h : p.Valid) : p.next.b*p.x=p.next.l*p.next.x-p.next.y^2 := by
  have rel := h.exchange
  dsimp [next] at rel ⊢
  linear_combination -p.b*p.x*rel

theorem Valid.trace (h : p.Valid) : p.next.a*p.l=p.next.l*p.x-p.next.x^2*p.next.y := by
  have rel := h.exchange
  dsimp [next] at rel ⊢
  linear_combination -p.l*rel

theorem next_cancel (h : p.Valid) (g : q.Valid) (u : IsUnit (p.a*p.b))
    (e : p.next=q.next) : p=q := by
  have ub := isUnit_of_mul_isUnit_right u
  have e1 : p.a*p.b=q.a*q.b := congrArg a e
  have e2 : p.a*p.b*p.b=q.a*q.b*q.b := congrArg b e
  rw [←e1] at e2
  have eb := u.mul_left_cancel e2
  rw [←eb] at e1
  have ea := ub.mul_right_cancel e1
  have ex : p.x=q.x := by
    apply (show IsUnit p.next.b from u.mul ub).mul_left_cancel
    rw [h.left,e,g.left]
  have el : p.l=q.l := by
    apply (show IsUnit p.next.a from u).mul_left_cancel
    rw [h.trace,e,ex,g.trace]
  exact State.ext ea eb ex (congrArg x e) el

theorem go_unit (u : IsUnit (p.a*p.b)) (k : ℕ) : IsUnit ((p.go k).a*(p.go k).b) := by
  induction k with
  | zero => exact u
  | succ k ih => exact ih.mul (ih.mul (isUnit_of_mul_isUnit_right ih))

theorem go_cancel (h : p.Valid) (g : q.Valid) (u : IsUnit (p.a*p.b)) (k : ℕ)
    (e : p.go k=q.go k) : p=q := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih (next_cancel (h.travel k) (g.travel k) (go_unit u k) e)

theorem returns [Finite R] (h : p.Valid) (u : IsUnit (p.a*p.b)) (N : ℕ) :
    ∃ k : ℕ, N<k ∧ p.go (3*k)=p := by
  obtain ⟨i,j,ne,eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => p.go (3*((N+1)*i)))
  have aux (i j : ℕ) (lt : i<j) (eq : p.go (3*((N+1)*i))=p.go (3*((N+1)*j))) :
      ∃ k : ℕ, N<k ∧ p.go (3*k)=p := by
    refine ⟨(N+1)*(j-i),lt_of_lt_of_le (Nat.lt_succ_self N)
      (Nat.le_mul_of_pos_right _ (by omega)),?_⟩
    have he : 3*((N+1)*j)=3*((N+1)*(j-i))+3*((N+1)*i) := by
      rw [←mul_add,←mul_add,Nat.sub_add_cancel lt.le]
    rw [he,go_add] at eq
    exact (go_cancel h (h.travel _) u _ eq).symm
  rcases ne.lt_or_gt with lt|lt
  · exact aux i j lt eq
  exact aux j i lt eq.symm

#print axioms returns
end State
end ThreeCubesResearch.GURec
