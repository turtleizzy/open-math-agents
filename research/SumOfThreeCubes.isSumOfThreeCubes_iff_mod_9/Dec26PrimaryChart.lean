import Dec26CharacterSum

/-! A uniform primary Eisenstein argument attached to a coprime pair.
Only split primes can divide its norm. -/
namespace ThreeCubesResearch.CubicPower
open EisensteinResidual QuadraticAlgebra TripleReciprocity InertResidualFactors

def turn (x y : ℤ) : Eis :=
  if 3 ∣ y then plain x y else if 3 ∣ x then plain (y-x) (-x) else factor x y

def chart (a b : ℤ) : Eis :=
  if 3 ∣ a+b then turn (a-(a+b)/3) ((a+b)/3) else turn a b

def linear (a b : ℤ) := if 3 ∣ a+b then 9*((a+b)/3) else a+b

structure Admissible (C : Eis) : Prop where
  primitive : IsCoprime C.re C.im
  unit : ¬3∣C.norm
  primary : 3∣C.im

variable {C : Eis} {x y a b : ℤ}

theorem turn_norm (x y : ℤ) : (turn x y).norm = Q x y := by
  unfold turn
  split_ifs <;> simp only [norm_plain,norm_factor,Q]; ring

lemma turn_admissible (co : IsCoprime x y) (hs : ¬3∣x+y) :
    Admissible (turn x y) := by
  have h3 : ¬3∣(turn x y).norm := by
    rw [turn_norm,Q,←norm_factor]
    exact norm_three hs
  refine ⟨?_,h3,?_⟩
  · unfold turn
    split_ifs
    · exact co
    · obtain ⟨u,v,h⟩ := co
      change IsCoprime (y-x) (-x)
      exact ⟨v,-u-v,by linear_combination h⟩
    · obtain ⟨u,v,h⟩ := co
      change IsCoprime (-y) (x-y)
      exact ⟨-u-v,u,by linear_combination h⟩
  · unfold turn
    split_ifs with hy hx
    · exact hy
    · exact dvd_neg.mpr hx
    · change 3∣x-y
      have cases (u : ℤ) (h : ¬3∣u) : u%3=1 ∨ u%3=2 := by omega
      rcases cases x hx with h|h <;> rcases cases y hy with k|k <;> omega

theorem chart_properties (co : IsCoprime a b) :
    Admissible (chart a b) ∧ IsCoprime (chart a b).norm (linear a b) ∧
    (chart a b).norm * linear a b = a^3+b^3 := by
  unfold chart linear
  split_ifs with h
  · obtain ⟨s,hs⟩ := h
    have hx : (a+b)/3=s := by omega
    rw [hx]
    have cs : IsCoprime a s := by
      obtain ⟨x,y,e⟩ := co
      exact ⟨x-y,3*y,by linear_combination e-y*hs⟩
    have na : ¬3∣a := by
      intro d
      exact Int.prime_three.not_isUnit (co.isUnit_of_dvd' d (by omega))
    have cm : IsCoprime (a-s) s := by
      obtain ⟨x,y,e⟩ := cs
      exact ⟨x,x+y,by linear_combination e⟩
    have hc := turn_admissible cm (by simpa using na)
    have h3 : IsCoprime (turn (a-s) s).norm 9 := by
      rw [show (9:ℤ)=3^2 by decide]
      exact (Int.prime_three.coprime_iff_not_dvd.mpr hc.unit).symm.pow_right
    have cp : IsCoprime (turn (a-s) s).norm s := by
      rw [turn_norm]
      obtain ⟨x,y,e⟩ := cs.pow_left (m:=2)
      exact ⟨x,y+3*x*(a-s),by unfold Q;linear_combination e⟩
    refine ⟨hc,h3.mul_right cp,?_⟩
    rw [turn_norm,show b=3*s-a by omega,Q]
    ring
  · refine ⟨turn_admissible co h,?_,?_⟩
    · rw [turn_norm]
      exact (sum_coprime co h).symm
    · rw [turn_norm,Q];ring

theorem Admissible.split (h : Admissible C) {p : ℕ} (hp : p.Prime)
    (hd : (p:ℤ)∣C.norm) : p%3=1 := by
  have ne : p%3≠0 := by
    intro e
    have d : (3:ℤ)∣(p:ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero e
    exact h.unit (dvd_trans d hd)
  have ni : p%3≠2 := by
    intro e
    rw [norm_formula] at hd
    exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp
      (inert_coprime hp e h.primitive) hd
  omega

theorem Admissible.conjugates (h : Admissible C) : IsCoprime C (star C) := by
  have hz := h.unit
  rw [norm_formula] at hz
  exact EisensteinCube.conjugates_coprime h.primitive
    (Int.prime_three.coprime_iff_not_dvd.mpr hz)

#print axioms chart_properties
end ThreeCubesResearch.CubicPower
