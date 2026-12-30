import Dec30QCLeapCost

/-! A line with a recovered first center and an independent second normal cannot carry another rational tangency. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem conflict (e : Laws n T S a) (u : Obs T S r h W) (v0 : Obs T S q i V)
    (hr : 2^s ≤ r) (hq : 2^j ≤ q) (tr : r ≤ 2^g) (tq : q ≤ 2^f)
    (b : a ≤ h) (m : 120000*h+i < s) (z : 10000*h+2*i < j)
    (ur : a+3*h+f < s*2) (uq : a+3*i+g < j*2)
    (d : cross W V ≠ 0) : ¬ Tangency n (dot W (T r)) (dot V (T q)) W V := by
  intro t
  obtain ⟨A,D,k⟩ := u.center e b (by omega) hr
  have old := u.move e v0.support hr tq ur
  have new := v0.move e u.support hq tr uq
  have l := v0.lift e.row u.pos
  rw [mul_comm q r] at new l
  have val : (q:ℤ)^2 ∣ cube (T (r*q))-n :=
    (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left q r)) 2).trans
      (e.row.precise _ (Nat.mul_pos u.pos v0.pos))
  have ap := e.pos
  have sm : (2:ℤ)^(a+h) < r := by
    exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
      (by omega : a+h < s)).trans_le hr
  have w := e.basic _ _ _ u.support u.nz u.line u.box sm
  have b' : (r:ℤ) ∣ dot V (T r)-dot V (T q) := by
    rw [← new]
    exact u.measure e.row v0.pos _
  have eq := exact_plane k e.nc (by omega) w u.box v0.box d t b' hr m
  have x : dot (A-D • T (r*q)) V=0 := by rw [← as_dot,charge,eq,new,sub_self]
  exact d (k.parallel e.nn (square_force k.level (k.tangent old) val x l e.nc
    k.lift.nz k.lift.fa k.lift.fd v0.box hq (by omega)))

#print axioms conflict
end
end Leap

end ThreeCubesResearch.QC
