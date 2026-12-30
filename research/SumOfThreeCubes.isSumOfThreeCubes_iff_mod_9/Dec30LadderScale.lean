import Mathlib.Tactic

/-! Integer exponents for the interpolation argument. -/
namespace ThreeCubesResearch.Ladder

/-- The integer variable X tends to infinity, the modulus is X^(4*m b). -/
def order (b : ℕ) := 10*b
def m (b : ℕ) := (order b)^2
def depth (b : ℕ) := 4*m b
def side (b : ℕ) := 2*m b+1
def step (b : ℕ) := m b+3*order b
def cap (b : ℕ) := m b-3*order b
def price (b : ℕ) := step b+side b
def cell (b : ℕ) := 2*m b*order b+m b-order b+3

variable {b : ℕ}

theorem scales (p : 0< b) : 10≤ order b ∧ 10*order b≤ m b := by
  have h : 10≤ order b := by unfold order;omega
  exact ⟨h,by unfold m; rw [sq]; exact Nat.mul_le_mul_right _ h⟩

theorem scale_eqs (p : 0< b) :
    0< depth b ∧ cap b+price b=depth b+1 ∧ step b+(cap b+2*m b)=depth b ∧
    price b< depth b ∧ side b< depth b := by
  obtain ⟨a,u⟩ := scales p
  unfold depth price step cap side
  omega

theorem costs (p : 0< b) :
    10*b*price b≤(6*b+1)*(step b+depth b) ∧
    10*b*side b≤(6*b+1)*(0+depth b) := by
  unfold price side step depth m order
  constructor <;> nlinarith

theorem cell_size (p : 0< b) :
    cap b+3+(side b+1)*order b=cell b ∧
    cap b+3+2*m b+(side b+1)*(order b-1)≤ cell b ∧
    cell b*(order b+1+order b)< depth b*(order b*(order b+1)) := by
  obtain ⟨a,u⟩ := scales p
  have e : cap b+3*order b=m b := by unfold cap;omega
  have w : cell b+order b=2*m b*order b+m b+3 := by unfold cell;omega
  have d : (side b+1)*(order b-1)+(side b+1)=(side b+1)*order b := by
    rw [←Nat.mul_succ,show (order b-1).succ=order b by omega]
  have s : side b+1=2*m b+2 := by rfl
  have l : cap b+3+(side b+1)*order b=cell b := by rw [s];nlinarith
  refine ⟨l,by omega,?_⟩
  have k : m b=(order b)^2 := rfl
  have h : 5*order b+3< m b := by omega
  unfold depth
  nlinarith [congrArg (fun z => z*(order b+1+order b)) w]

#print axioms costs
#print axioms cell_size

end ThreeCubesResearch.Ladder
