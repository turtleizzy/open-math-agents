import Dec30NXURational

/-! Combined obstruction, local points and rational triples, plus one soluble level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Tangent

structure Blocked (u : ℤ) : Prop where
  level : target u%9=2 ∨ target u%9=7
  integral : ¬∃ x y z : ℤ, x^3+y^3+z^3=target u ∧ x+y=u
  adic : ∀ p : ℕ, [Fact p.Prime] → ∃ x y z : ℤ_[p], x^3+y^3+z^3=target u ∧ x+y=u
  modular : ∀ m : ℕ, m≠0 → ∃ x y z : ℤ, x+y=u ∧ (m:ℤ)∣x^3+y^3+z^3-target u

theorem blocked {u : ℤ} (h : ¬2∣u) (i : bad u) : Blocked u :=
  ⟨allowed i.1,forbid i, fun _ _ => adic h,modular h⟩

theorem family {m u : ℤ} (j : ¬2∣m) (k : 3∣m) (e : (u-m^3)^2=4) :
    Blocked u ∧ ∀ n : ℕ,
      ∃ x y z : ℚ, x^3+y^3+z^3=target u ∧ x+y=u ∧ 3^n∣z.den := by
  have t : u=m^3+2 ∨ u=m^3-2 := by
    have f : (u-m^3-2)*(u-m^3+2)=0 := by linear_combination e
    rcases mul_eq_zero.mp f with a|a <;> omega
  have v : ¬2∣m^3 := mt Int.prime_two.dvd_of_dvd_pow j
  have w := DyadicNorm.cubic m
  have z : bad u := by unfold bad;omega
  exact ⟨blocked (by omega) z,tower z.1 e (by omega) k⟩

theorem twenty_nine :
    target 29=171506 ∧ Blocked 29 ∧
    (-12:ℤ)^3+19^3+55^3=target 29 ∧
    (524/9:ℚ)^3+(-263/9)^3+(-29/3)^3=target 29 ∧ (524/9:ℚ)+(-263/9)=29 := by
  refine ⟨?_,blocked (by decide) (by decide),?_,?_,?_⟩ <;> norm_num [target]

#print Blocked
#check family
#print axioms family
#print axioms twenty_nine
end Tangent

end ThreeCubesResearch.NX
