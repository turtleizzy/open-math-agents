import Dec30QCRimObserve

/-! Nearby observations of suitable relative sizes must give the same projective normal. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Obs.lift (u : Obs T S q h v) (row : Row n T) (p : 0 < r) :
    Seven.parallel q v (T (q*r)) := by
  have y (i : Fin 3) := dvd_neg.mpr
    (row.compatible _ _ u.pos (Nat.mul_pos u.pos p) (dvd_mul_right q r) i)
  simp only [neg_sub] at y
  exact align u.line (dvd_refl _) y

theorem Obs.measure (u : Obs T S r h W) (row : Row n T) (p : 0 < q) (v : Vec) :
    (r:ℤ) ∣ dot v (T r)-dot v (T (r*q)) := by
  have d : (r:ℤ) ∣ dot v (T (r*q)-T r) :=
    Seven.dot_dvd _ (row.compatible _ _ u.pos (Nat.mul_pos u.pos p) (dvd_mul_right _ _))
  rwa [swap_dot,MeshContact.dot_sub,swap_dot,swap_dot (T r),← neg_sub,dvd_neg] at d

theorem meeting (e : Laws n T S a) (u : Obs T S r h W) (v0 : Obs T S q i v)
    (hr : 2^s ≤ r) (hq : 2^j ≤ q) (tr : r ≤ 2^g) (tq : q ≤ 2^f)
    (b : a ≤ h) (y : 1000*h < s)
    (m : 250*h+3*i < s) (z : 10000*h+3*i < j)
    (ur : a+3*h+f < s*2) (uq : a+3*i+g < j*2) : cross W v=0 := by
  obtain ⟨A,D,k⟩ := u.center e b y hr
  have old := u.move e v0.support hr tq ur
  have new := v0.move e u.support hq tr uq
  have l := v0.lift e.row u.pos
  rw [mul_comm q r] at new l
  have t : Fit 2 (a+3*i) (dot v (T (r*q))) := new.symm ▸ v0.value e
  have val : (q:ℤ) ∣ cube (T (r*q))-n := (Int.ofNat_dvd.mpr (dvd_mul_left q r)).trans
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (e.row.precise _ (Nat.mul_pos u.pos v0.pos)))
  have ap := e.pos
  exact k.overlap e.nc old val l v0.box t (u.measure e.row v0.pos _) hr hq (by omega) (by omega)

#print axioms Obs.lift
#print axioms Obs.measure
#print axioms meeting
end
end Rim

end ThreeCubesResearch.QC
