import Dec30QCTunnelVec
import Dec30QCRotorCriterion

/-! A defect at any coordinate of a prime gives one fixed multiplier in the tangent elimination. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor

def defect (p : ℕ) (D : ℤ) (A : Vec) (F : ℕ → Vec) (r : Fin 3) (e : ℕ) : Prop :=
  ¬(p:ℤ)^e ∣ A r-D*F (p^e) r

def weight (p : ℕ) (A : Vec) (r : Fin 3) (e : ℕ) : ℤ :=
  A 0^2*Block.coeff A r*(p:ℤ)^(e*5)

def alpha (A : Vec) (D : ℤ) (U : Vec) :=
  A 0^2*polar (A-D • U) U

theorem replace_tail (hp : p.Prime) (d : (p:ℤ)^i ∣ a*b) (e : ¬(p:ℤ)^j ∣ b) :
    (p:ℤ)^i ∣ a*(p:ℤ)^j := by
  rw [← Nat.cast_pow,Int.natCast_dvd,mul_comm,Int.natAbs_mul,
    ← Nat.dvd_gcd_mul_iff_dvd_mul] at d
  rw [← Nat.cast_pow,Int.natCast_dvd] at e
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^i) b.natAbs)
  have g : k ≤ j := by
    by_contra! bad
    apply e
    exact ((Nat.pow_dvd_pow _ bad.le).trans (dvd_of_eq eq.symm)).trans (Nat.gcd_dvd_right _ _)
  rw [eq] at d
  rw [← Nat.cast_pow,← Nat.cast_pow,Int.natCast_dvd,mul_comm,Int.natAbs_mul,Int.natAbs_natCast]
  exact d.trans (mul_dvd_mul_right (Nat.pow_dvd_pow p g) _)

variable {r : Fin 3} {e : ℕ}

theorem defect.lift (h : defect p D A F r e) (f : Row n F) (hp : p.Prime)
    (a : Anchor n D A U B F) (pb : 0 < B) (d : p^e ∣ B) :
    ¬(p:ℤ)^e ∣ (A-D • U) r := by
  intro v
  have u := dvd_add ((Int.ofNat_dvd.mpr d).trans (a.near r))
    (f.compatible _ _ (pow_pos hp.pos e) pb d r)
  rw [Nat.cast_pow,sub_add_sub_cancel] at u
  apply h
  rw [show A r-D*F (p^e) r=(A-D • U) r+D*(U r-F (p^e) r) by simp;ring]
  exact dvd_add v (dvd_mul_of_dvd_right u _)

theorem defect.lower (h : defect p D A F r e) (f : Row n F) (hp : p.Prime)
    (u : Anchor n D A U B F) (pb : 0 < B) (d : p^i ∣ B)
    (eq : cube A=n*D^3) (k : (B:ℤ) ∣ a*alpha A D U) :
    (p:ℤ)^i ∣ a*weight p A r e := by
  unfold weight
  rw [← mul_assoc a]
  by_cases small : i ≤ e*5
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ small) _
  have pe : p^e ∣ B := (Nat.pow_dvd_pow _ (by omega : e ≤ i)).trans d
  have nz : ¬ (p:ℤ)^(e*5) ∣ (A-D • U) r^5 := by
    rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)]
    exact h.lift f hp u pb pe
  apply replace_tail hp _ nz
  have val : (B:ℤ) ∣ cube U-n :=
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans u.precise
  unfold alpha at k
  rw [← mul_assoc] at k
  rw [← Nat.cast_pow,← mul_assoc a]
  exact (Int.ofNat_dvd.mpr d).trans (Block.eliminate rfl eq u.plane val k r)

#print axioms defect.lower

end
end Tunnel

end ThreeCubesResearch.QC
