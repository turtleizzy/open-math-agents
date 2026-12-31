import Mathlib

/-! Cubic-ring arithmetic for θ³+6θ+4=0. -/
namespace ThreeCubesResearch.VT.Unit

set_option maxHeartbeats 2000000

@[ext]
structure T where
  a : ℤ
  b : ℤ
  c : ℤ

def E : T := ⟨1,0,0⟩
def P : T := ⟨-1,-1,1⟩
def Q : T := ⟨51,-5,8⟩

def T.mul (x y : T) : T :=
  ⟨x.a*y.a-4*(x.b*y.c+x.c*y.b),
   x.a*y.b+x.b*y.a-6*(x.b*y.c+x.c*y.b)-4*x.c*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a-6*x.c*y.c⟩

def T.N (x : T) : ℤ :=
  x.a^3-12*x.a^2*x.c+6*x.a*x.b^2+12*x.a*x.b*x.c+36*x.a*x.c^2-
    4*x.b^3-24*x.b*x.c^2+16*x.c^3

def pow (x : T) : ℕ → T
  | 0 => E
  | n+1 => x.mul (pow x n)

variable (x y z : T)

theorem left : E.mul x=x := by ext <;> simp [E,T.mul]
theorem right : x.mul E=x := by ext <;> simp [E,T.mul]

theorem assoc : (x.mul y).mul z=x.mul (y.mul z) := by
  ext <;> simp only [T.mul] <;> ring

theorem pq : P.mul Q=E := by ext <;> norm_num [P,Q,E,T.mul]
theorem qp : Q.mul P=E := by ext <;> norm_num [P,Q,E,T.mul]

theorem pnorm : (P.mul x).N=x.N := by
  simp only [T.N,T.mul,P]
  ring

theorem qnorm : (Q.mul x).N=x.N := by
  rw [←pnorm,←assoc,pq,left]

theorem add (m n : ℕ) : pow x (m+n)=(pow x m).mul (pow x n) := by
  induction m with
  | zero => rw [zero_add,pow,left]
  | succ m ih => rw [Nat.succ_add,pow,pow,ih,assoc]

theorem three : pow x 3=x.mul (x.mul x) := by simp only [pow,right]

theorem thrice (m : ℕ) : pow x (3*m)=pow (pow x 3) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,add_comm,add,ih];rfl

def Orbit (x : T) := (∃ i, x=pow P i) ∨ ∃ i, x=pow Q i

theorem orbit_P (h : Orbit (P.mul x)) : Orbit x := by
  rw [show x=Q.mul (P.mul x) by rw [←assoc,qp,left]]
  rcases h with ⟨i,h⟩|⟨i,h⟩
  · rw [h]
    cases i with
    | zero => exact .inr ⟨1,rfl⟩
    | succ k => rw [pow,←assoc,qp,left];exact .inl ⟨k,rfl⟩
  rw [h]
  exact .inr ⟨i+1,rfl⟩

theorem orbit_Q (h : Orbit (Q.mul x)) : Orbit x := by
  rw [show x=P.mul (Q.mul x) by rw [←assoc,pq,left]]
  rcases h with ⟨i,h⟩|⟨i,h⟩
  · rw [h]
    exact .inl ⟨i+1,rfl⟩
  rw [h]
  cases i with
  | zero => exact .inl ⟨1,rfl⟩
  | succ k => rw [pow,←assoc,pq,left];exact .inr ⟨k,rfl⟩

#print axioms assoc
#print axioms pnorm
#print axioms orbit_P
#print axioms orbit_Q

end ThreeCubesResearch.VT.Unit
