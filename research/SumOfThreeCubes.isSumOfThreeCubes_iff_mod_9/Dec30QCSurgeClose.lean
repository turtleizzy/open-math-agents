import Dec30QCSurgeResidual

/-! Removing a bounded residual factor leaves enough simultaneous tests for the effective integrality theorem. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem abs_left (a : (q:ℤ) ∣ z*t) : (q:ℤ) ∣ (z.natAbs:ℤ)*t := by
  rwa [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,← Int.natAbs_mul,← Int.natCast_dvd]

theorem Scope.tests (e : Scope n T b h)
    (k : (↑(full b):ℤ) ∣ x*w^3)
    (g : ∀ i, (↑(full b):ℤ) ∣ z*(E*T (full b) i-P i)-w*v i) :
    Patch.Tests T E P (x*z).natAbs (b^76000) := by
  intro m p l i
  have d : m^3 ∣ full b := Finset.dvd_lcm (f:=id)
    (Finset.mem_Icc.mpr ⟨pow_pos p _,Nat.pow_le_pow_left l 3⟩)
  have y := (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)).trans d
  have u := (Int.ofNat_dvd.mpr d).trans k
  have a : (m:ℤ) ∣ x*w := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp
    rw [Nat.cast_pow] at u
    rw [mul_pow,pow_succ' x]
    rw [show x*(x^2)*w^3=x^2*(x*w^3) by ring]
    exact dvd_mul_of_dvd_right u _
  have c := (Int.ofNat_dvd.mpr y).trans (g i)
  have r := e.row.compatible _ _ p (Nat.lcmUpto_pos _) y i
  apply abs_left
  rw [show x*z*(P i-E*T m i)=
    x*z*E*(T (full b) i-T m i)-
      x*(z*(E*T (full b) i-P i)-w*v i)-x*w*v i by ring]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right r _) (dvd_mul_of_dvd_right c _))
    (dvd_mul_of_dvd_left a _)

theorem Scope.close (e : Scope n T b h)
    (z0 : Fit 2 h z) (nz : z ≠ 0) (en : E ≠ 0) (fd : Fit 2 h E) (a : Box 2 h P)
    (u : x ≠ 0) (fx : Fit 2 (60*h) x)
    (k : (↑(full b):ℤ) ∣ x*w^3)
    (g : ∀ i, (↑(full b):ℤ) ∣ z*(E*T (full b) i-P i)-w*v i) : False := by
  have l := e.room
  have y := e.window
  have p := e.size
  have d := e.tests k g
  have ht : (x*z).natAbs*E.natAbs ≤ 2^(b^2) := by
    rw [← Int.natAbs_mul]
    have sz := (((fx.mul z0).mul fd).mono (by omega : 60*h+h+h ≤ b^2)).le
    rw [← Int.natCast_natAbs] at sz
    exact_mod_cast sz
  have cost := y.cost.trans (Nat.pow_le_pow_right e.pos (by decide : 2 ≤ 4))
  have val (q) (hq : 2^(b^2) < q) : sz (T q)^3 ≤ (b:ℤ)^4*q^4 := by
    have m := y.growth _ (Nat.lt_two_pow_self.trans hq)
    rw [Nat.cast_pow] at m
    exact m.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast e.pos) (by decide)) (by positivity))
  obtain ⟨V,_,t⟩ := Patch.effective e.big y.nc e.row val cost en
    (Int.natAbs_pos.mpr (mul_ne_zero u nz)) ht (a.mono (by omega)).size d
  exact e.no ⟨V 0,V 1,V 2,t.symm⟩

#print axioms Scope.tests
#print axioms Scope.close
end
end Surge

end ThreeCubesResearch.QC
