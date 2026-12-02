import BinaryCubicSurjectivity
import PairSumFibers

/-! Integral local solutions of diagonal binary cubic equations, by lifting a
smooth residue or using finite-field surjectivity at good primes. -/

namespace ThreeCubesResearch.ResidualPadic
open Polynomial

theorem simple {p : ℕ} [Fact p.Prime] (k B R : ℤ)
    (value : (k:ZMod p)*(R:ZMod p)^3+B=0)
    (slope : 3*(k:ZMod p)*(R:ZMod p)^2≠0) :
    ∃ x : ℤ_[p], (k:ℤ_[p])*x^3+B=0 := by
  let f : ℤ[X] := C k*X^3+C B
  have V : ((f.eval R:ℤ):ZMod p)=0 := by simpa [f] using value
  have D : f.derivative.eval R=3*k*R^2 := by
    simp [f,derivative_mul];ring
  obtain ⟨x,hx,_⟩ := PairSumFibers.hensel_simple f R V (by rw [D];simpa using slope)
  exact ⟨x,by simpa [f] using hx⟩

def Smooth (m n : ℤ) (p : ℕ) := ∃ z u : ZMod p,
  z^3+(m:ZMod p)*u^3=(n:ZMod p) ∧ (3*z^2≠0 ∨ 3*(m:ZMod p)*u^2≠0)

theorem lift {m n : ℤ} {p : ℕ} [Fact p.Prime] (ok : Smooth m n p) :
    ∃ z u : ℤ_[p], z^3+(m:ℤ_[p])*u^3=n := by
  obtain ⟨z,u,e,h⟩ := ok
  let Z : ℤ := z.val
  let U : ℤ := u.val
  have Z0 : (Z:ZMod p)=z := by simp [Z]
  have U0 : (U:ZMod p)=u := by simp [U]
  rcases h with h|h
  · obtain ⟨x,hx⟩ := simple (p:=p) 1 (m*U^3-n) Z
      (by push_cast;rw [Z0,U0];linear_combination e) (by simpa [Z0] using h)
    exact ⟨x,U,by push_cast at hx;linear_combination hx⟩
  · obtain ⟨y,hy⟩ := simple (p:=p) m (Z^3-n) U
      (by push_cast;rw [Z0,U0];linear_combination e) (by simpa [U0] using h)
    exact ⟨Z,y,by push_cast at hy;linear_combination hy⟩

theorem regular {m n : ℤ} {p : ℕ} [Fact p.Prime] (big : 11≤p)
    (non : (m:ZMod p)≠0) (target : (n:ZMod p)≠0) : Smooth m n p := by
  have three : (3:ZMod p)≠0 := by
    intro h
    have d : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).1 h
    have := Nat.le_of_dvd (by decide : 0<3) d
    omega
  have disc : BinaryCubicValues.discriminant (1:ZMod p) 0 0 m≠0 := by
    have h : BinaryCubicValues.discriminant (1:ZMod p) 0 0 m= -(3^3*(m:ZMod p)^2) := by
      unfold BinaryCubicValues.discriminant;ring
    rw [h];exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ three) (pow_ne_zero _ non))
  obtain ⟨z,u,eq⟩ := BinaryCubicValues.nonsingular_surjective big disc target
  have E : z^3+(m:ZMod p)*u^3=n := by simpa [BinaryCubicValues.form] using eq
  refine ⟨z,u,E,?_⟩
  by_cases zz : z=0
  · have un : u≠0 := by intro uu;apply target;simpa [zz,uu] using E.symm
    exact Or.inr (mul_ne_zero (mul_ne_zero three non) (pow_ne_zero _ un))
  · exact Or.inl (mul_ne_zero three (pow_ne_zero _ zz))

theorem prime_ne_zero {p q : ℕ} [Fact p.Prime] (prime : q.Prime) (ne : p≠q) :
    (q:ZMod p)≠0 := by
  intro bad
  exact ne (((Nat.dvd_prime prime).mp ((ZMod.natCast_eq_zero_iff _ _).mp bad)).resolve_left
    (Fact.out : p.Prime).ne_one)

end ThreeCubesResearch.ResidualPadic
