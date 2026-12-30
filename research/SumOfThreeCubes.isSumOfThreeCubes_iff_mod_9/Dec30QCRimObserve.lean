import Dec30QCRimOverlap

/-! A very short observation at an active modulus recovers a center of small dyadic height. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Obs (T : ℕ → Vec) (S : Finset ℕ) (q h : ℕ) (v : Vec) : Prop where
  support : Supported S q
  nz : v ≠ 0
  line : Seven.parallel q v (T q)
  box : Box 2 h v

theorem Obs.value (u : Obs T S q h v) (e : Laws n T S a) :
    Fit 2 (a+3*h) (dot v (T q)) := e.price q v h u.support u.nz u.line u.box

theorem Obs.pos (u : Obs T S q h v) : 0 < q := u.support.pos

theorem Obs.center (u : Obs T S q h v) (e : Laws n T S a)
    (b : a ≤ h) (k : 1000*h < j) (lo : 2^j ≤ q) :
    ∃ A D, Center n (dot v (T q)) q (240*h) v (T q) A D := by
  have small : (2:ℤ)^(a+h) < q := by
    exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
      (by omega : a+h < j)).trans_le lo
  have basic := e.basic q v h u.support u.nz u.line u.box small
  have val := cube_mod e.row u.pos
  have d : Data n (dot v (T q)) q (4*h) v (T q) :=
    ⟨e.nn,e.val.mono (by omega),(u.value e).mono (by omega),
      u.box.mono (by omega),basic,val,(track u.line).match_grad val⟩
  rw [show 240*h=60*(4*h) by omega]
  exact d.center (by have := e.pos;omega) (by omega) lo rfl

theorem Obs.move (u : Obs T S q h v) (e : Laws n T S a)
    (w : Supported S r) (hq : 2^j ≤ q) (hr : r ≤ 2^k)
    (y : a+3*h+k < j*2) : dot v (T (q*r))=dot v (T q) := by
  apply e.flow q r v h u.support w u.line u.box
  have t : (r:ℤ) ≤ (2:ℤ)^k := by exact_mod_cast hr
  have l : (2:ℤ)^j ≤ q := by exact_mod_cast hq
  calc
    _ ≤ (2:ℤ)^(a+3*h)*2^k := mul_le_mul_of_nonneg_left t (by positivity)
    _ = (2:ℤ)^(a+3*h+k) := (pow_add ..).symm
    _ < (2:ℤ)^(j*2) := pow_lt_pow_right₀ (by decide) y
    _ ≤ _ := by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) l _

#print axioms Obs.center
#print axioms Obs.move
end
end Rim

end ThreeCubesResearch.QC
