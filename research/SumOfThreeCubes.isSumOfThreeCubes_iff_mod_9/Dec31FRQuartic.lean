import Dec29BlockMoments

/-! Smoothness of the quartic for the reverse polar projection.
Everything here holds over any field of characteristic zero. -/
namespace ThreeCubesResearch.FR.Reverse
set_option maxHeartbeats 700000

variable {R : Type} [Field R]
abbrev Tri (R : Type) := Fin 3 → R

def F (B : Tri R) := B 0^3+B 1^3+B 2^3
def P (B N : Tri R) := B 0*N 0^2+B 1*N 1^2+B 2*N 2^2
def Q (B N : Tri R) := 3*P B N^2-4*P N B*F N

/-- The partial with respect to the ith coordinate of N. -/
def partialQ (B N : Tri R) (i : Fin 3) :=
  12*P B N*B i*N i-4*B i^2*F N-12*P N B*N i^2

variable {B N : Tri R}

theorem rotateP (B N : Tri R) (i : Fin 3) :
    P B N = B i*N i^2+B (i+1)*N (i+1)^2+B (i+2)*N (i+2)^2 := by
  fin_cases i
  · rfl
  · change _ = B 1*N 1^2+B 2*N 2^2+B 0*N 0^2
    unfold P; ring
  change _ = B 2*N 2^2+B 0*N 0^2+B 1*N 1^2
  unfold P; ring

theorem rotateF (B : Tri R) (i : Fin 3) :
    F B = B i^3+B (i+1)^3+B (i+2)^3 := by
  have h := rotateP B B i
  unfold P at h
  unfold F
  linear_combination h

theorem polar_zero (b : F B ≠ 0) (h : ∀ i, F B ≠ B i^3)
    (f : F N = 0) (x : P B N = 0) (y : P N B = 0) : N = 0 := by
  ext i
  rw [rotateP _ _ i] at x y
  rw [rotateF _ i] at f
  have e := Block.fifth (a:=B i) (b:=B (i+1)) (c:=B (i+2)) (x:=N i)
    (y:=N (i+1)) (z:=N (i+2)) (l:=1) (by rw [one_mul,y]) (by rw [one_mul,x])
    (by rw [one_mul,f])
  rw [one_mul,← rotateF _ i,
    show B (i+2)^3+B i^3 = F B - B (i+1)^3 by rw [rotateF B i];ring,
    show B i^3+B (i+1)^3 = F B - B (i+2)^3 by rw [rotateF B i];ring] at e
  have t := (mul_eq_zero.mp e).resolve_left (mul_ne_zero
    (mul_ne_zero b (sub_ne_zero.mpr (h _))) (sub_ne_zero.mpr (h _)))
  exact eq_zero_of_pow_eq_zero t

theorem root_identity (B N : Tri R) (i : Fin 3) :
    (2*F N*B i-3*P B N*N i)^2 = -F N*partialQ B N i+3*N i^2*Q B N := by
  unfold partialQ Q
  ring

def mix (B N M : Tri R) := B 0*N 0*M 0+B 1*N 1*M 1+B 2*N 2*M 2

theorem differential (B N M : Tri R) (t : R) :
    Q B (N+t • M) = Q B N + t * (partialQ B N 0 * M 0 +
      partialQ B N 1 * M 1 + partialQ B N 2 * M 2) +
      t^2 * (12*mix B N M^2 + 6*P B N*P B M - 12*P N B*P N M - 12*P M B*P M N) +
      t^3 * (12*mix B N M*P B M - 4*P N B*F M - 12*P M B*P N M) + t^4 * Q B M := by
  have a : P B (N+t • M) = P B N+2*t*mix B N M+t^2*P B M := by
    simp [P,mix];ring
  have b : P (N+t • M) B = P N B+t*P M B := by simp [P];ring
  have c : F (N+t • M) = F N+3*t*P M N+3*t^2*P N M+t^3*F M := by
    simp [P,F];ring
  have d : partialQ B N 0 * M 0 + partialQ B N 1 * M 1 + partialQ B N 2 * M 2 =
      12*P B N*mix B N M-4*P M B*F N-12*P N B*P M N := by
    unfold partialQ mix P;ring
  unfold Q
  rw [a,b,c,d];ring

variable [CharZero R]

theorem smooth (b : F B ≠ 0) (h : ∀ i, F B ≠ B i^3) (n : N ≠ 0)
    (g : Q B N = 0) : ∃ i, partialQ B N i ≠ 0 := by
  by_contra! z
  have e (i : Fin 3) : 2*F N*B i=3*P B N*N i := by
    apply sub_eq_zero.mp
    exact eq_zero_of_pow_eq_zero (show (_:R)^2=0 by rw [root_identity,z,g];ring)
  have f : F N = 0 := by
    by_contra d
    have x : P B N = 0 := by
      apply (mul_eq_zero.mp (show F N*P B N=0 from ?_)).resolve_left d
      have a := e 0
      have j := e 1
      have k := e 2
      unfold P F at *
      linear_combination -(N 0)^2*a-(N 1)^2*j-(N 2)^2*k
    have v (i : Fin 3) : B i = 0 := by
      have a := e i
      rw [x,mul_zero,zero_mul] at a
      exact (mul_eq_zero.mp a).resolve_left (mul_ne_zero (by norm_num) d)
    exact b (by simp [F,v])
  unfold Q at g
  rw [f,mul_zero,sub_zero] at g
  have x : P B N = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp g).resolve_left (by norm_num))
  have y : P N B = 0 := by
    by_contra v
    apply n
    ext i
    have a := z i
    unfold partialQ at a
    rw [x,f,mul_zero,mul_zero,zero_mul,zero_mul,sub_zero,zero_sub,neg_eq_zero] at a
    exact eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp a).resolve_left (mul_ne_zero (by norm_num) v))
  exact n (polar_zero b h f x y)

#print axioms differential
#print axioms smooth
end ThreeCubesResearch.FR.Reverse
