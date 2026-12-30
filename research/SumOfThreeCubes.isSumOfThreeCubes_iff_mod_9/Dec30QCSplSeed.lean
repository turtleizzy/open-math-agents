import Dec30QCSplReduce

/-! A discriminant minus fifteen norm and the obstruction to representing one. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

def norm (a b : ℤ) := a^2+a*b+4*b^2

theorem discrim_eq (a b : ℤ) : 4*norm a b=(2*a+b)^2+15*b^2 := by
  unfold norm
  ring

structure Data (l q c : ℤ) : Prop where
  pos : 0 < l
  tr : 2*c+q=5
  eq : norm c q=5*l^3
  cop : IsCoprime q l

theorem gcd_one (h : 4*l^3-3*q^2=5) : IsCoprime q l := by
  let g : ℤ := Int.gcd q l
  have x : g ∣ q := Int.gcd_dvd_left ..
  have y : g ∣ l := Int.gcd_dvd_right ..
  have e : g^2 ∣ 5 := by
    rw [←h]
    exact dvd_sub (dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd y 2).trans
      (pow_dvd_pow _ (by decide : 2≤3))) _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd x _) _)
  have a := Int.le_of_dvd (by decide : (0:ℤ)<5) e
  have b : 0 ≤ g := by unfold g; positivity
  have v : g ≤ 2 := by by_contra! m; nlinarith
  have t : g=1 := by interval_cases g <;> first | rfl | norm_num at e
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  unfold g at t
  exact_mod_cast t

theorem data (h : 4*l^3-3*q^2=5) : ∃ c, Data l q c := by
  have hl : 0 < l := by
    by_contra! v
    nlinarith [mul_nonpos_of_nonpos_of_nonneg v (sq_nonneg l)]
  have hq : 2 ∣ 5-q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have z := congrArg (fun i : ℤ => (i:ZMod 2)) h
    push_cast at z ⊢
    exact (by decide : ∀ x y : ZMod 2, 4*x^3-3*y^2=5 → 5-y=0) _ _ z
  obtain ⟨c,e⟩ := hq
  have v : 2*c+q=5 := by omega
  refine ⟨c,hl,v,?_,gcd_one h⟩
  have p := discrim_eq c q
  rw [v] at p
  linarith

theorem Data.no_small (s : Data l q c) (z w : ℤ) : z^2+15*w^2 ≠ 4*l := by
  intro bad
  have tab : ∀ b x y : ZMod 5,
      4*x^3-3*b^2=5 → y^2=4*x → b=0 ∧ x=0 := by
    decide
  have m : 4*l^3-3*q^2=5 := by
    have r := discrim_eq c q
    rw [s.tr,s.eq] at r
    linarith
  have m₁ := congrArg (fun i : ℤ => (i:ZMod 5)) m
  have m₂ := congrArg (fun i : ℤ => (i:ZMod 5)) bad
  push_cast at m₁ m₂
  rw [show (15:ZMod 5)=0 by decide,zero_mul,add_zero] at m₂
  obtain ⟨u,v⟩ := tab _ _ _ m₁ m₂
  obtain ⟨x,y,g⟩ := s.cop
  have e := congrArg (fun i : ℤ => (i:ZMod 5)) g
  push_cast at e
  rw [u,v,mul_zero,mul_zero,zero_add] at e
  exact (by decide : (0:ZMod 5) ≠ 1) e

#print axioms data
#print axioms Data.no_small

end Spl

end ThreeCubesResearch.QC
