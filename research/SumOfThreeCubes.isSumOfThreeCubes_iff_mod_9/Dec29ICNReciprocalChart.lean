import Dec29AGISplitChart

/-! Cancellation at reciprocal moduli on the split chart. -/
namespace ThreeCubesResearch.ICN.Reciprocal
open ThreeCubesResearch.AGI.SplitChart

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def levelAt (b d r k : ℤ) := (d*b)^3-r^3+d*r*k
def factorAt (d r : ℤ) := d^2*r^3
def smallD (b d r k : ℤ) := 3*b*(d*k^2+3*k*r^2+9*d^2*b^3*r)
def smallP (b d r k : ℤ) := -27*levelAt b d r k*d*b^3
def smallQ (b d r k : ℤ) :=
  2*d*k^3-18*k^2*r^2-27*d^4*b^6-27*d*b^3*r^3-27*d^2*b^3*r*k
def smallR (b d r k : ℤ) := 9*levelAt b d r k*b*k

theorem phase_parameter (b d r n : ℤ) :
    d*r ∣ n-((d*b)^3-r^3) ↔ ∃ k : ℤ, n = levelAt b d r k := by
  unfold levelAt
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by linear_combination hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by linear_combination hk⟩

theorem normalization (b d r k : ℤ) :
    let n := levelAt b d r k
    let G := factorAt d r
    D n (d*b) r = G * smallD b d r k ∧
    P n (d*b) r = G * smallP b d r k ∧
    Q n (d*b) r = G * smallQ b d r k ∧
    R n (d*b) r = G * smallR b d r k := by
  dsimp only [levelAt,factorAt,smallD,smallP,smallQ,smallR,D,P,Q,R,M,h]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem smallLevel (b d r k : ℤ) :
    let p := smallP b d r k
    let q := smallQ b d r k
    4*levelAt b d r k*(smallD b d r k)^3=p*(p^2-q^2)+4*(smallR b d r k)^3 := by
  dsimp only [smallP,smallQ,smallR,smallD,levelAt]
  ring

theorem smallChart (b d r k : ℤ) :
    let p := smallP b d r k
    let q := smallQ b d r k
    X p q ^3+Y p q ^3+Z p q (smallR b d r k)^3 =
      levelAt b d r k * Z p q (smallD b d r k)^3 :=
  transfer _ _ _ _ _ (smallLevel b d r k)

theorem transferred (p q c g : ℤ) :
    X (g*p) (g*q) = g^3 * X p q ∧
    Y (g*p) (g*q) = g^3 * Y p q ∧
    Z (g*p) (g*q) (g*c) = g^3 * Z p q c := by
  unfold X Y Z H
  exact ⟨by ring,by ring,by ring⟩

theorem reduced_Q_d (b d r k : ℤ) :
    d ∣ smallQ b d r k + 18*k^2*r^2 := by
  refine ⟨2*k^3 - 27*d^3*b^6 - 27*b^3*r^3 - 27*d*b^3*r*k,?_⟩
  unfold smallQ
  ring

theorem reduced_Q_b (b d r k : ℤ) :
    b ∣ smallQ b d r k - 2*k^2*(d*k-9*r^2) := by
  refine ⟨-27*d^4*b^5 - 27*d*b^2*r^3 - 27*d^2*b^2*r*k,?_⟩
  unfold smallQ
  ring

theorem transfer_primitive {F : Type*} [Field F] {p q : F}
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hx : 9*p*(p^2-q^2)+q*(9*p^2-q^2) = 0)
    (hy : 9*p*(p^2-q^2)-q*(9*p^2-q^2) = 0) :
    p = 0 ∧ q = 0 := by
  have h₁ : 2 * (3:F)^2 * (p*(p^2-q^2)) = 0 := by linear_combination hx + hy
  have h₄ : 2 * (q*(9*p^2-q^2)) = 0 := by linear_combination hx - hy
  have h₅ := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero h₂ (pow_ne_zero _ h₃))
  have h₆ := (mul_eq_zero.mp h₄).resolve_left h₂
  by_cases hp : p = 0
  · refine ⟨hp,?_⟩
    have hq : q^3 = 0 := by rw [hp] at h₆; linear_combination -h₆
    exact eq_zero_of_pow_eq_zero hq
  have he := (mul_eq_zero.mp h₅).resolve_left hp
  have hq : q ≠ 0 := by
    intro hz
    rw [hz] at he
    exact pow_ne_zero 2 hp (by linear_combination he)
  have hf := (mul_eq_zero.mp h₆).resolve_left hq
  have h₇ : (2:F)^3 * p^2 = 0 := by linear_combination hf - he
  exact (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ hp) h₇).elim

#print axioms phase_parameter
#print axioms normalization
#print axioms smallLevel
#print axioms smallChart
#print axioms transferred
#print axioms reduced_Q_d
#print axioms reduced_Q_b
#print axioms transfer_primitive
end ThreeCubesResearch.ICN.Reciprocal
