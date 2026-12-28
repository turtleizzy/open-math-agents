import Dec27GEPair

/-! A locally soluble Thue equation with all coefficients quadratic or
smaller in the oriented level. Algebraic transfer and local identities. -/

namespace ThreeCubesResearch.Dec27GE.Pair

variable {R : Type*} [CommRing R]

def F (P Q s u : R) := s^3-6*P*Q*s*u^2+3*P*Q*(P+Q)*u^3

theorem move (P Q s u : R) :
    (s-Q*u)^3+(s-P*u)^3+((P+Q)*u-s)^3 = F P Q s u := by
  unfold F
  ring

theorem normalize (P Q m L v u : R) (h : 3*(P+Q) = m*L) :
    F P Q (m*v) u = m*g (m^2) (6*P*Q) (P*Q*L) v u := by
  unfold F g
  linear_combination P*Q*u^3*h

def G₁ (m v u : R) := g (m^2) (6*(m-1)) (3*(m-1)) v u
def G₉ (N v u : R) := g (3*N^2) (2*(9*N-1)) (3*(9*N-1)) v u
def P₃ (N : R) := N-9
def Q₃ (N : R) := 64*N+9
def G₃ (N v u : R) := g (9*N^2) (6*P₃ N*Q₃ N) (65*P₃ N*Q₃ N) v u

theorem first (m v u : R) : F (m-1) 1 (m*v) u = m*G₁ m v u := by
  unfold F G₁ g
  ring

theorem nine (N v u : R) : F (9*N-1) 1 (3*N*v) u = 9*N*G₉ N v u := by
  unfold F G₉ g
  ring

theorem three (N v u : R) :
    F (P₃ N) (Q₃ N) (3*N*v) u = 3*N*G₃ N v u := by
  unfold F G₃ g P₃ Q₃
  ring

theorem labels (N : R) :
    P₃ N + Q₃ N = 65*N ∧
    3*N - 3^3 = 3*P₃ N ∧
    4^3*(3*N)-(-3)^3 = 3*Q₃ N := by
  unfold P₃ Q₃
  constructor
  · ring
  constructor <;> ring

theorem hard_at_three (h v : R) :
    let N := 3*h-1
    G₃ N v (-1) - 1 = 3*(3*N^2*v^3-2*P₃ N*Q₃ N*v
      -12480*h^2+45175*h-11917) := by
  dsimp only [G₃, g, P₃, Q₃]
  ring

theorem doubled (m u : R) :
    F (m-1) 1 (2*u) u = (3*m^2-15*m+20)*u^3 := by
  unfold F
  ring

theorem target (m c P Q v u a : ℤ) (h : F P Q (c*v) u = m*a) :
    ∃ x y z : ℤ, x+z=P*u ∧ y+z=Q*u ∧ x+y+z=c*v ∧ x^3+y^3+z^3=m*a := by
  refine ⟨c*v-Q*u,c*v-P*u,(P+Q)*u-c*v,by ring,by ring,by ring,?_⟩
  rw [move, h]

private def pick₁ : Fin 7 → ℤ × ℤ
  | 0 => (1,3)
  | 1 => (1,0)
  | 2 => (1,1)
  | 3 => (0,-1)
  | 4 => (-1,-3)
  | 5 => (1,-2)
  | _ => (0,1)

private def pick₉ : Fin 7 → ℤ × ℤ
  | 0 => (1,-3)
  | 1 => (-1,2)
  | 2 => (1,1)
  | 3 => (0,1)
  | 4 => (-1,0)
  | 5 => (0,-1)
  | _ => (1,-2)

private def pick₃ : Fin 7 → ℤ × ℤ
  | 0 => (0,-1)
  | 1 => (0,1)
  | 2 => (1,0)
  | 3 => (-1,1)
  | 4 => (-1,1)
  | 5 => (1,0)
  | _ => (0,1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem seven : ∀ a : Fin 7,
    G₁ (a.val:ℤ) (pick₁ a).1 (pick₁ a).2 % 7 = 1 ∧
    G₉ (a.val:ℤ) (pick₉ a).1 (pick₉ a).2 % 7 = 1 ∧
    G₃ (a.val:ℤ) (pick₃ a).1 (pick₃ a).2 % 7 = 1 := by
  decide +kernel

#print axioms move
#print axioms normalize
#print axioms first
#print axioms nine
#print axioms three
#print axioms labels
#print axioms hard_at_three
#print axioms doubled
#print axioms target
#print axioms seven

end ThreeCubesResearch.Dec27GE.Pair
