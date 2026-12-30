import Dec30NXAGapPole

/-! Arbitrarily large primes in each integral pair sum, even when the unique small local pair sum supports infinitely many rational points. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

variable {p a c t u : ℤ} {H W : ℕ}

theorem choose (H W : ℕ) :
    ∃ a c t k p : ℤ, p=P a c t k ∧ Suitable H p ∧ 4*(W:ℤ)+3 < |p| := by
  obtain ⟨a,c,t,k,m,h,_,f⟩ := family H
  obtain ⟨u,g,_,i⟩ := Solid.arbitrarily (m:=m) (n:=1) isCoprime_one_right h.ne'
    one_ne_zero k 0 (4*(W:ℤ)+3)
  let p := P a c t u
  have s : Suitable H p := f _ ((g.pow 3).mul_right _)
  have e : u∣p := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3≠0)) _
  have j : p≠0 := by have := s.1;omega
  have w := Nat.le_of_dvd (Int.natAbs_pos.mpr j) (Int.natAbs_dvd_natAbs.mpr e)
  have e' : |u| ≤ |p| := by
    rw [←Int.natCast_natAbs,←Int.natCast_natAbs]
    exact_mod_cast w
  exact ⟨a,c,t,u,p,rfl,s,i.trans_le ((le_abs_self _).trans e')⟩

theorem from_class (h : p=P a c t u) (s : Suitable H p)
    (i : 4*(W:ℤ)+3 < |p|) : ∃ n : ℤ, n < -(W:ℤ) ∧ Properties H n := by
  obtain ⟨k,v⟩ : 32∣p-5 := by have := s.2.1;omega
  obtain ⟨r,j⟩ : 9∣p-2 := by have := s.1;omega
  let n := -6-80*k-256*k^2
  have f : 4*n=1-p^2 := by
    rw [show p=32*k+5 by omega]
    dsimp [n]
    ring
  have b : p^2=4+9*(4*r+9*r^2) := by
    rw [show p=9*r+2 by omega]
    ring
  refine ⟨n,?_,make h s f (by omega) (by dsimp [n];omega)⟩
  have e : 1≤|p| := by omega
  nlinarith only [sq_abs p,f,i,e,mul_nonneg (sub_nonneg.mpr e) (abs_nonneg p)]

theorem gap (H W : ℕ) :
    ∃ n : ℤ, n < -(W:ℤ) ∧ n%9=6 ∧ Approx n 1 ∧
      (∀ j : ℕ, ∃ x y z : ℚ, x^3+y^3+z^3=n ∧ x+y=1 ∧ 2^j∣z.den) ∧
      (∀ x y z : ℚ, x^3+y^3+z^3=n → x+y=1 → 2∣z.den) ∧
      (∀ h : ℤ, ¬ Large H h → (Local n h ↔ h=1)) ∧
      (∀ x y z : ℤ, x^3+y^3+z^3=n → Large H (x+y) ∧ Large H (y+z) ∧ Large H (z+x)) := by
  obtain ⟨_,_,_,_,_,e,s,i⟩ := choose H W
  obtain ⟨n,b,k⟩ := from_class e s i
  refine ⟨n,b,k.1,one k.1,k.2.2.2.1,k.2.2.2.2,fun _ => k.unique,?_⟩
  intro x y z e
  exact ⟨k.large (z:=z) (by linear_combination e),k.large e,
    k.large (z:=y) (by linear_combination e)⟩

#check gap
#print axioms gap

end AGap

end ThreeCubesResearch.NX
