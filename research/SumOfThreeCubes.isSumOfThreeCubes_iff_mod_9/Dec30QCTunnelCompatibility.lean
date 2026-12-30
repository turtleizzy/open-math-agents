import Dec30QCTunnelRecord

/-! Linear relations transfer to the recorded integers modulo the fourth power of a common scale. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}


theorem lower_anchor (f : Row n F) (h : Anchor n D A U Y F)
    (px : 0 < X) (py : 0 < Y) (d : X ∣ Y) : Anchor n D A U X F := by
  refine ⟨h.plane, (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d) _).trans h.precise,?_⟩
  intro i
  simpa only [sub_add_sub_cancel] using dvd_add
    ((Int.ofNat_dvd.mpr d).trans (h.near i)) (f.compatible _ _ px py d i)

theorem Record.dvd (l : Record P S H J m n D K A F X u r)
    (h : Record P S H J m n D K A F X v s)
    (k : Record P S H J m n D K A F Y w t)
    (f : Row n F) (slow : RootBarrier.Slow 1 3 F)
    (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (px : 0 < X) (py : 0 < Y) (dx : B ∣ X) (dy : B ∣ Y)
    (eq : eqn u v w a b c) :
    (B:ℤ)^4 ∣ a*r+b*s-c*t := by
  obtain ⟨K',N,budget⟩ := Budget.exists slow D A 1
  have big : 0 < X^2*Y^2 := by positivity
  obtain ⟨U,z⟩ := anchor f budget (P.prime 0) (cp 0) big
  have hx := lower_anchor f z (pow_pos px 2) big (dvd_mul_right _ _)
  have hy := lower_anchor f z (pow_pos py 2) big (dvd_mul_left _ _)
  have x := (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr dx) 4).trans (l.lift U hx)
  have y := (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr dx) 4).trans (h.lift U hx)
  have z := (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr dy) 4).trans (k.lift U hy)
  have e : a*r+b*s-c*t =
      c*(m*charge D K A U w-t)-(a*(m*charge D K A U u-r)+b*(m*charge D K A U v-s)) := by
    linear_combination m*(charge_linear D K A U eq)
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right z _)
    (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))

theorem Record.size (l : Record P S H J m n D K A F X u r)
    (h : Record P S H J m n D K A F X v s)
    (k : Record P S H J m n D K A F Y w t)
    (f : Row n F) (slow : RootBarrier.Slow 1 3 F)
    (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (px : 0 < X) (py : 0 < Y) (dx : B ∣ X) (dy : B ∣ Y)
    (fr : Free P B) (pj : 0 < J) (cop : B.Coprime J)
    (eq : eqn u v w a b c) (ne : a*r+b*s-c*t ≠ 0) :
    (B:ℤ)^5 ≤ |a*r+b*s-c*t| := by
  obtain ⟨G,le,cp',dr,ds,dt⟩ := l.ends.divisor h.ends k.ends
    (Nat.le_of_dvd px dx) (Nat.le_of_dvd py dy) fr pj cop
  have x := l.dvd h k f slow cp px py dx dy eq
  have y := dvd_sub (dvd_add (dvd_mul_of_dvd_right dr a) (dvd_mul_of_dvd_right ds b))
    (dvd_mul_of_dvd_right dt c)
  have d := cp'.isCoprime.pow_left.mul_dvd x y
  rw [pow_succ]
  apply le_trans (mul_le_mul_of_nonneg_left (show (B:ℤ) ≤ G by exact_mod_cast le)
    (by positivity))
  exact Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr d)

#print axioms Record.size

end
end Tunnel

end ThreeCubesResearch.QC
