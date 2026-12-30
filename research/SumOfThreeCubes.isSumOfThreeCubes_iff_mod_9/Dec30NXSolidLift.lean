import Dec30NXSolidCRT

/-! Quadratic lifting and a convenient interface to the finite local models. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p m n a b c x y z : ℤ} {j : ℕ}

theorem quad (e : p∣a*x^2+b*x+c) (w : IsCoprime (2*a*x+b) p) (k : ℕ) :
    ∃ y : ℤ, x ≡ y [ZMOD p] ∧ p^k ∣ a*y^2+b*y+c := by
  have g : ∀ j : ℕ, ∃ y : ℤ, x ≡ y [ZMOD p] ∧ p^(j+1) ∣ a*y^2+b*y+c := by
    intro j
    induction j with
    | zero => exact ⟨x,Int.ModEq.refl _,by simpa using e⟩
    | succ j ih =>
      obtain ⟨y,i,u,o⟩ := ih
      obtain ⟨r,s,t⟩ := cop_transfer ((i.mul_left (2*a)).add_right b) w
      refine ⟨y-p^(j+1)*u*r,i.trans (Int.modEq_iff_dvd.mpr ⟨-p^j*u*r,?_⟩),
        u*s+a*p^j*u^2*r^2,?_⟩
      · rw [pow_succ]
        ring
      rw [pow_succ] at o
      rw [pow_succ,pow_succ]
      linear_combination o-p^j*p*u*t
  obtain ⟨y,i,t⟩ := g k
  exact ⟨y,i,(pow_dvd_pow _ (Nat.le_succ _)).trans t⟩

def Image (m n : ℤ) (X : Eis) : Prop :=
  ∃ A C R : Eis, EqE m (27*X) (norm3 (n:Eis) A C R)

theorem image_one (m n : ℤ) : Image m n 1 := by
  refine ⟨3,0,0,?_⟩
  rw [show norm3 (n:Eis) 3 0 0=27*1 by unfold norm3;ring]
  exact EqE.refl _ _

theorem bound_prime (h : Prime p) (i : ¬p^(j+1)∣x) (k : ℕ) : Bound (p^k) j x := by
  intro q hq v t
  have e : (q:ℤ)∣p := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow v
  have b : Associated (q:ℤ) p := (Nat.prime_iff_prime_int.mp hq).associated_of_dvd h e
  exact i ((pow_dvd_pow_of_dvd b.symm.dvd _).trans t)

theorem from_image (hp : Prime p) (k : ℕ) (h : ¬p^3∣z) (i : ¬p^2∣(line x).norm)
    (e : z^3 ≡ n-(line x).norm [ZMOD p^k]) (g : Image (p^k) n (line x)) :
    Seed n (p^k) := by
  obtain ⟨A,B,C,t⟩ := g
  exact ⟨x,z,A,B,C,bound_prime hp h k,bound_prime hp i k,
    by simpa using e.add_right (line x).norm,t⟩

theorem line_formula (x : ℤ) : (line x).norm=3*x^2-3*x+1 := by
  rw [norm_formula]
  dsimp [line]
  ring

#print axioms quad
#print axioms from_image

end Solid

end ThreeCubesResearch.NX
