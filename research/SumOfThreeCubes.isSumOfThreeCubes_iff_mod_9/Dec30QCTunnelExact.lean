import Dec30QCTunnelCompatibility

/-! Smallness and common factors turn the congruence into exact transport. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}

theorem Heads.top (h : Heads P S H J X r) (sx : Span p q B X)
    (ca : |a| ≤ price p q K L) :
    (H:ℤ)*|a*r| ≤ price p q K L*S*(↑(p*q:ℕ):ℤ)^5*(B:ℤ)^5 := by
  have ub : (X:ℤ) ≤ (↑(p*q:ℕ):ℤ)*B := by exact_mod_cast sx.top
  rw [abs_mul,mul_left_comm,mul_assoc (price p q K L*(S:ℤ)),← mul_pow,
    mul_assoc (price p q K L)]
  apply mul_le_mul ca (h.small.trans _) (by positivity) ((abs_nonneg _).trans ca)
  gcongr

theorem Record.equal (l : Record P S H J m n D K A F X u r)
    (h : Record P S H J m n D K A F X v s)
    (k : Record P S H J m n D K A F Y w t)
    (f : Row n F) (slow : RootBarrier.Slow 1 3 F)
    (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (px : 0 < X) (py : 0 < Y) (sx : Span p q B X) (sy : Span p q B Y)
    (fr : Free P B) (pj : 0 < J) (cop : B.Coprime J)
    (big : 3*price p q K L*S*(↑(p*q:ℕ):ℤ)^5 < (H:ℤ))
    (ca : |a| ≤ price p q K L) (cb : |b| ≤ price p q K L) (cc : |c| ≤ price p q K L)
    (eq : eqn u v w a b c) : a*r+b*s=c*t := by
  by_contra ne
  have lo := l.size h k f slow cp px py sx.sub sy.sub fr pj cop eq (sub_ne_zero.mpr ne)
  have pb : 0 < B := sx.pos
  have cmp := mul_lt_mul_of_pos_right big (show 0 < (B:ℤ)^5 by positivity)
  have x := l.ends.top sx ca
  have y := h.ends.top sx cb
  have z := k.ends.top sy cc
  have top : |a*r+b*s-c*t| ≤ |a*r|+|b*s|+|c*t| :=
    (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have l0 := mul_le_mul_of_nonneg_left (lo.trans top) (Int.natCast_nonneg H)
  linarith only [l0,x,y,z,cmp]

#print axioms Record.equal

end
end Tunnel

end ThreeCubesResearch.QC
