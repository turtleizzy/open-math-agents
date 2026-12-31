import Dec31FRRadical
import Dec29BlockCoefficient
import Dec29StrideLinear

/-! Recovery of a low rational point from congruences. No primality or squarefree condition on the modulus. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

/-- An affine system with small integer coefficients. -/
structure Small (R n : ℤ) (P : Vec → ℤ → Prop) : Prop where
  big : 16 ≤ R
  level : Cost R 1 n
  someRow : ∃ A a, P A a ∧ A ≠ 0
  normal : ∀ A a, P A a → ∀ i, Cost R 1 (A i)
  charge : ∀ A a, P A a → Cost R 1 a

/-- The gradient need only annihilate the *integer* directions of the system. -/
structure Fit (n : ℤ) (P : Vec → ℤ → Prop) (m : ℕ) (X : Vec) : Prop where
  level : (m:ℤ) ∣ cube X - n
  row : ∀ A a, P A a → (m:ℤ) ∣ dot A X - a
  normal : ∀ V, (∀ A a, P A a → dot V A = 0) → (m:ℤ) ∣ polar V X

structure Large (R n : ℤ) (P : Vec → ℤ → Prop) : Prop extends Small R n P where
  witness : ∃ (m : ℕ) (X : Vec), R^100 < (m:ℤ) ∧ Fit n P m X

/-- One rational coordinate of controlled height, with a uniform error at any modulus. -/
structure Read (R n : ℤ) (P : Vec → ℤ → Prop) (i : Fin 3) (u v : ℤ) : Prop where
  nz : v ≠ 0
  top : Cost R 100 u
  bot : Cost R 100 v
  error : ∀ m X, Fit n P m X → (m:ℤ) ∣ (u-v*X i)^2

theorem Small.two (h : Small R n P) : 2 ≤ R := le_trans (by decide) h.big

theorem Large.force (h : Large R n P) (e : Cost R k x) (b : k ≤ 100)
    (f : ∀ m X, Fit n P m X → (m:ℤ) ∣ x) : x = 0 := by
  obtain ⟨m,X,l,g⟩ := h.witness
  by_contra t
  exact (l.trans_le (Int.le_of_dvd (abs_pos.mpr t) ((dvd_abs _ _).mpr (f m X g)))).not_ge
    (e.raise h.two b)

theorem two_cost (h : 2 ≤ R) : Cost R 1 2 := single (by simpa using h)

theorem zero_cost (h : 2 ≤ R) (k : ℕ) : Cost R k 0 := by
  have : 0 ≤ R := by omega
  simpa [Cost] using (pow_nonneg this k)

theorem read_linear (h : Small R n P) (d : v ≠ 0) (a : Cost R k u) (b : Cost R l v)
    (ka : k ≤ 100) (lb : l ≤ 100)
    (f : ∀ m X, Fit n P m X → (m:ℤ) ∣ u-v*X i) : Read R n P i u v :=
  ⟨d,a.raise h.two ka,b.raise h.two lb,fun m X g => dvd_pow (f m X g) (by decide)⟩

#print axioms Large.force
#print axioms read_linear

end
end ThreeCubesResearch.AC
