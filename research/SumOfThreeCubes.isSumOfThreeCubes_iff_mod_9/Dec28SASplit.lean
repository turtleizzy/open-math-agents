import Dec28SALocal

/-! Exactly the split divisors of the second sextic factor admit the shifted root. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r j z b : ℤ} {U : Vec ℤ}

theorem split_of_sqrt (hc : IsCoprime b 6) (h : b ∣ z^2+3) : Split b := by
  intro p hp hd
  have cp := hc.of_isCoprime_of_dvd_left hd
  have nd := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp cp
  have nt : p ≠ 2 := by rintro rfl; exact nd (by decide)
  have nu : p ≠ 3 := by rintro rfl; exact nd (by decide)
  have ht : 3 < p := by have := hp.two_le; omega
  have h₀ : p%3 ≠ 0 := fun he =>
    nu ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero he)).symm
  by_contra hi
  have hs : p%3=2 := by omega
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd_trans hd h)
  push_cast at hh
  have he : (z:ZMod p)^2+3*(1:ZMod p)^2=0 := by simpa using hh
  have : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero (inert_norm hp ht hs he).2

theorem solve_residue {a : ℤ} (cp : IsCoprime b a) (t : ℤ) :
    ∃ r : ℤ, t ≡ a*r [ZMOD b] := by
  obtain ⟨m,u,e⟩ := cp
  exact ⟨u*t,Int.modEq_iff_dvd.mpr ⟨-m*t,by linear_combination t*e⟩⟩

namespace Params

variable (p : Params n k C D U)

theorem split_of_root (hb : b ∣ p.v) (h : b ∣ C+r^2) : Split b := by
  obtain ⟨z,hz⟩ := solve_residue (p.v_G.of_isCoprime_of_dvd_left hb) (9*k*r)
  have cp : IsCoprime p.v 6 := p.v_unit.of_mul_right_left.of_isCoprime_of_dvd_right (by decide)
  apply split_of_sqrt (z:=z) (cp.of_isCoprime_of_dvd_left hb)
  apply (p.v_G.of_isCoprime_of_dvd_left hb).pow_right (n:=2) |>.dvd_of_dvd_mul_left
  rw [show p.G^2*(z^2+3)=(p.G*z)^2+3*p.G^2 by ring]
  apply ((hz.pow 2).add_right (3*p.G^2)).dvd_iff.mp
  rw [show (9*k*r)^2+3*p.G^2 = 81*k^2*(C+r^2)-6*scaleTwo n*p.v by
    linear_combination 3*p.G_square]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hb _)

theorem root_of_split (hb : b ∣ p.v) (hs : Split b) : ∃ r : ℤ, b ∣ C+r^2 := by
  obtain ⟨z,hz⟩ := hs.sqrt
  have cp : IsCoprime b (9*k) :=
    (p.v_unit.of_isCoprime_of_dvd_right ⟨2,by ring⟩).of_isCoprime_of_dvd_left hb
  obtain ⟨r,hr⟩ := solve_residue cp (p.G*z)
  refine ⟨r,?_⟩
  apply (cp.pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [show (9*k)^2*(C+r^2)=(9*k)^2*C+(9*k*r)^2 by ring]
  apply ((hr.pow 2).add_left ((9*k)^2*C)).dvd_iff.mp
  rw [mul_pow p.G z]
  apply ((hz.mul_left (p.G^2)).add_left ((9*k)^2*C)).dvd_iff.mpr
  rw [show (9*k)^2*C+p.G^2*(-3)=6*scaleTwo n*p.v by linear_combination -3*p.G_square]
  exact dvd_mul_of_dvd_right hb _

theorem lift_root (hb : b ∣ p.v) (h : b ∣ C+r^2) :
    ∃ r' : ℤ, r ≡ r' [ZMOD b] ∧ b^2 ∣ p.liftTerm r' := by
  have cp := ((p.v_lH.of_isCoprime_of_dvd_left hb).mul_right
    ((p.v_two.of_isCoprime_of_dvd_left hb).mul_right (p.root_coprime hb h)))
  obtain ⟨m,u,e⟩ := cp
  have d : b ∣ p.liftTerm r :=
    dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb _) _) (dvd_mul_of_dvd_right h _)
  obtain ⟨c,hc⟩ := d
  refine ⟨r+b*(u*c),Int.modEq_iff_dvd.mpr ⟨u*c,by ring⟩,
    m*c-2*p.l*p.H*(u*c)^2,?_⟩
  unfold liftTerm at hc ⊢
  linear_combination hc-b*c*e

theorem lift_iff (hb : b ∣ p.v) : (∃ r : ℤ, b^2 ∣ p.liftTerm r) ↔ Split b := by
  constructor
  · rintro ⟨r,h⟩
    exact p.split_of_root hb (p.liftTerm_root hb h)
  intro hs
  obtain ⟨r,hr⟩ := p.root_of_split hb hs
  obtain ⟨r',_,hr'⟩ := p.lift_root hb hr
  exact ⟨r',hr'⟩

#print axioms split_of_sqrt
#print axioms split_of_root
#print axioms root_of_split
#print axioms lift_root
#print axioms lift_iff

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra
