import Dec30QCSurgeTransverse

/-! The residual factor supplies only a bounded part of the common modulus. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Scope.cofactor (e : Scope n T b h) (x : Patch.Wave T (b^2) r W)
    (y : Patch.Wave T (b^2) j V) (a : Box 2 h P) (l : Box 2 h (cross W V))
    (z0 : Fit 2 h z) (nz : z ≠ 0) (cf : cube (cross W V) ≠ 0)
    (pp : polar P (cross W V) ≠ 0) (d : polar (cross W V) P=0)
    (q0 : q ∣ full b) (u : (q:ℤ) ∣ 3*z*polar P (cross W V)+w*cube (cross W V))
    (g : ∀ i, (↑(full b):ℤ) ∣ z*(E*T (full b) i-P i)-w*cross W V i) :
    q ≤ 2^(60*h) := by
  have hp := e.size
  have k := Fit.lit Nat.prime_two (show |(3:ℤ)| ≤ 16 by decide)
  have m : Box 2 (7*h) (z • side P (cross W V)) :=
    (((a.scale l.cube).sub (l.scale (k.mul (a.polar l)))).scale z0).mono (by omega)
  apply e.transverse x y m _ q0 (side_near u (fun i => (Int.ofNat_dvd.mpr q0).trans (g i)))
  rw [Stride.polar_scale,side_det d]
  exact mul_ne_zero (pow_ne_zero _ nz)
    (mul_ne_zero (mul_ne_zero (by decide) cf) (pow_ne_zero _ pp))

theorem cancel_gcd (t : (q:ℤ) ∣ z*y^2) :
    (q:ℤ) ∣ (↑(q.gcd z.natAbs):ℤ)*y^2 := by
  rw [Int.natCast_dvd,Int.natAbs_mul,← Nat.dvd_gcd_mul_iff_dvd_mul] at t
  rwa [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]

theorem Scope.reduce (e : Scope n T b h) (x : Patch.Wave T (b^2) r W)
    (y : Patch.Wave T (b^2) j V) (a : Box 2 h P) (l : Box 2 h (cross W V))
    (z0 : Fit 2 h z) (nz : z ≠ 0) (cf : cube (cross W V) ≠ 0)
    (d : polar (cross W V) P=0) (level : cube P=n*E^3)
    (g : ∀ i, (↑(full b):ℤ) ∣ z*(E*T (full b) i-P i)-w*cross W V i) :
    ∃ c : ℤ, c ≠ 0 ∧ Fit 2 (60*h) c ∧ (↑(full b):ℤ) ∣ c*w^3 := by
  have hp := e.size
  have k := split_level level d
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (e.row.precise _ (Nat.lcmUpto_pos _))) g
  by_cases pp : polar P (cross W V)=0
  · rw [pp,mul_zero,zero_add,show w^2*(w*cube (cross W V))=cube (cross W V)*w^3 by ring] at k
    exact ⟨_,cf,l.cube.mono (by omega),k⟩
  let c := 3*z*polar P (cross W V)+w*cube (cross W V)
  let q := (full b).gcd c.natAbs
  have u : q ∣ full b := Nat.gcd_dvd_left ..
  have pr : 0 < q := Nat.pos_of_dvd_of_pos u (Nat.lcmUpto_pos _)
  have v : (q:ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have t := e.cofactor x y a l z0 nz cf pp d u v g
  have m : (↑(full b):ℤ) ∣ (q:ℤ)*w^2 := cancel_gcd (by rw [mul_comm]; exact k)
  refine ⟨q,by positivity,⟨Nat.prime_two,?_⟩,?_⟩
  · rw [abs_of_pos (by positivity : (0:ℤ) < q)]
    exact_mod_cast t
  rw [pow_succ,← mul_assoc]
  exact dvd_mul_of_dvd_left m _

#print axioms Scope.cofactor
#print axioms cancel_gcd
#print axioms Scope.reduce
end
end Surge

end ThreeCubesResearch.QC
