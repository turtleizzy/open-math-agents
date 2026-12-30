import Dec30VTScale

/-! Individual local cube tests give a simultaneous square-root cutoff in the fourth coordinate. -/
namespace ThreeCubesResearch.VT.Solo

open WT NX.Toric CubeDetect

set_option maxHeartbeats 2100000

variable {a b c d n m u v : ℤ} {i k t j H : ℕ} {f : ℕ → ℕ}

def Pass (f : ℕ → ℕ) (k t : ℕ) (a b c : ℤ) :=
  Log.Quiet f a k t ∧ Log.Quiet f b k t ∧ Log.Quiet f c k t

theorem Pass.turn (w : Pass f k t a b c) : Pass f k t b c a :=
  ⟨w.2.1,w.2.2,w.1⟩

def Payment (k t j H : ℕ) := ∀ i : ℕ, (3^t)^(3*i*j) ≤
  (3^(Log.overhead i)*(k+1)^(12*i+4))^j * H^(2*i+1)

theorem spend (z : Log.Track f) (h : Noncube m) (w : Log.Quiet f m k t)
    (g : volume m ^ j ≤ H) : Payment k t j H := by
  intro i
  calc
    _ = ((3^t)^(3*i))^j := by rw [pow_mul]
    _ ≤ (3^(Log.overhead i)*(k+1)^(12*i+4)*(volume m)^(2*i+1))^j :=
      Nat.pow_le_pow_left (Log.bound z h w i) _
    _ = (3^(Log.overhead i)*(k+1)^(12*i+4))^j * ((volume m)^j)^(2*i+1) := by
      rw [mul_pow,←pow_mul,mul_comm (2*i+1),pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)

theorem ordinary (z : Log.Track f) (q : Row n a b c d) (r : Primitive a b c) (l : d≠0)
    (w : Pass f k t a b c) (x : Noncube a) (y : Noncube b) (s : Noncube c) :
    Payment k t 3 (d.natAbs^2) := by
  rcases min_total q r l with g|g|g
  · exact spend z x w.1 g
  · exact spend z y w.2.1 g
  exact spend z s w.2.2 g

theorem special (z : Log.Track f) (q : Row n a b c d) (r : Primitive a b c) (l : d≠0)
    (w : Pass f k t a b c) (x : ¬Noncube a) :
    Menu.Cubes a b c ∨ Payment k t 4 ((n.natAbs+1)*d.natAbs^3) := by
  by_cases y : Noncube b
  · exact .inr (spend z y w.2.1 (fourth q l x y))
  exact .inl (recover q r l x y)

theorem fourth_of_third {x y : ℕ} (v : 0<x) (h : y^3≤x^2) (n : ℤ) :
    y^4≤(n.natAbs+1)*x^3 := by
  have j : y^3≤x^3 := h.trans (Nat.pow_le_pow_right v (by decide))
  have i := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp j
  rw [pow_succ y 3]
  exact (Nat.mul_le_mul h i).trans ((pow_succ x 2).symm.le.trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem any_row (z : Log.Track f) (q : Row n a b c d) (r : Primitive a b c) (l : d≠0)
    (w : Pass f k t a b c) :
    Menu.Cubes a b c ∨ Payment k t 4 ((n.natAbs+1)*d.natAbs^3) := by
  by_cases x : Noncube a
  case neg => exact special z q r l w x
  obtain ⟨q₁,r₁⟩ := Menu.turn q r
  by_cases y : Noncube b
  case neg =>
    exact (special z q₁ r₁ l w.turn y).imp_left (fun h => h.turn.turn)
  obtain ⟨q₂,r₂⟩ := Menu.turn q₁ r₁
  by_cases s : Noncube c
  case neg =>
    exact (special z q₂ r₂ l w.turn.turn s).imp_left (fun h => h.turn)
  right
  have j := Int.natAbs_pos.mpr l
  rcases min_total q r l with g|g|g
  · exact spend z x w.1 (fourth_of_third j g n)
  · exact spend z y w.2.1 (fourth_of_third j g n)
  exact spend z s w.2.2 (fourth_of_third j g n)

theorem slope (z : Log.Track f) (q : Mixed n a b c d) (w : Pass f k t a b c)
    (u₀ : u≠0) (v₀ : v≠0) (s : d*v=u*c) :
    Menu.Cubes a b c ∨ Payment k t 2 (factor n u v*d.natAbs) := by
  have l := linear q u₀ v₀ s
  by_cases x : Noncube a
  · exact .inr (spend z x w.1 ((Nat.pow_le_pow_left (le_max_left _ _) _).trans l))
  by_cases y : Noncube b
  · exact .inr (spend z y w.2.1 ((Nat.pow_le_pow_left (le_max_right _ _) _).trans l))
  exact .inl (recover q.row q.pr q.dn x y)

#print axioms ordinary
#print axioms any_row
#print axioms slope

end ThreeCubesResearch.VT.Solo
