import Dec29ICNFlexWild
import Dec29ICNFlexMark
import Dec26CubicJacobi

/-! A simultaneous test at three for the two marked ratios. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex
open EisensteinResidual FixedGrid CubicJacobi
abbrev K := FractionRing Eis
def w : K := algebraMap Eis K root

theorem primitive_w : IsPrimitiveRoot w 3 :=
  primitive_root.map_of_injective (IsFractionRing.injective Eis K)

def line (x y : ℤ) : Eis := x + root*y
def prod (x y z : ℤ) := line x y * ((z+y:ℤ):Eis)

theorem line_ram (x y : ℤ) : rho∣line x y ↔ 3∣x+y := by
  simp [line,rho_dvd,root]

theorem prod_diff (x y z : ℤ) :
    prod x y z-prod z y x = (1-root)*((x-z:ℤ):Eis)*y := by
  unfold prod line
  push_cast
  ring

theorem diff_dvd {x y z : ℤ} (h : 3 ∣ x-z) :
    rho^3∣prod x y z-prod z y x := by
  obtain ⟨k,hk⟩ := h
  have rw : 1-root=rho*root^2 := by decide +kernel
  rw [prod_diff,hk,rw,Int.cast_mul,Int.cast_ofNat]
  refine ⟨-root^2*k*y,?_⟩
  linear_combination rho*root^2*k*y*rho_sq

theorem diff_nine {x y z : ℤ} (hy : ¬3∣y)
    (h : rho^4∣prod x y z-prod z y x) : 9∣x-z := by
  have hr : rho^4=(9:Eis) := by decide +kernel
  rw [hr,prod_diff] at h
  obtain ⟨m,hm⟩ := h
  have t := congrArg QuadraticAlgebra.im hm
  norm_num [root] at t
  rw [show (1:Eis).im=0 by rfl, show (9:Eis).re=9 by rfl, show (9:Eis).im=0 by rfl] at t
  have d : 3^2∣(x-z)*y := ⟨-m.im,by linear_combination -t⟩
  exact (Int.prime_three.coprime_iff_not_dvd.mpr hy).pow_left.dvd_of_dvd_mul_right d

theorem Both.cross {n x y z : ℤ} (h : Both w n x y z) (b : prod z y x≠0) :
    Integral (n:Eis) (prod x y z) (prod z y x) := by
  apply clear (K:=K) _ b
  have e := Shares.mul h.1 (Shares.symm h.2)
  unfold prod line
  simp only [map_mul,map_add,map_intCast]
  push_cast
  rw [mul_comm ((z:K) + _)]
  exact e

theorem Both.nine {n x y z : ℤ} (h : Both w n x y z) (hn : 3∣n) (hu : ¬9∣n)
    (hy : ¬3∣y) (hx : ¬3∣x+y) (hz : ¬3∣z+y) (d : 3∣x-z) : 9∣x-z := by
  obtain ⟨m,rfl⟩ := hn
  have hm : ¬3∣m := by omega
  have hb : ¬rho∣prod z y x := by
    rw [prod,rho_prime.dvd_mul,line_ram,rho_int]
    tauto
  have H := h.cross (fun t=>hb (by rw [t];exact dvd_zero _))
  have e : ((3*m:ℤ):Eis)=rho^2*(-m) := by rw [rho_sq];push_cast;ring
  rw [e] at H
  have v : ¬rho∣-(m:Eis) := by rw [dvd_neg,rho_int];exact hm
  have M := square_parameter (fun t=>v (by rw [t];exact dvd_zero _)) H
  exact diff_nine hy (ram_ratio (fun i=>v (rho_prime.dvd_of_dvd_pow i)) hb M (diff_dvd d))

#print axioms primitive_w
#print axioms Both.cross
#print axioms Both.nine
end ThreeCubesResearch.ICN.Section.Flex
