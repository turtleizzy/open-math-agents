import Dec30QCTunnelMark

/-! The projected cost is independent of the exact tangent lift, and cannot vanish modulo the smaller modulus. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor

def charge (D K : ℤ) (A U : Vec) (v : Pt) :=
  Cost D A (K*v.1) (K*v.2) U

theorem charge_linear (D K : ℤ) (A U : Vec) (e : eqn u v w a b c) :
    a*charge D K A U u + b*charge D K A U v = c*charge D K A U w := by
  unfold charge Cost
  linear_combination 3*K*(A-D • U) 1*e.1 + 3*K*(A-D • U) 2*e.2

theorem charge_change {t : ℤ} (h : Pick A U (X^2) t (K*v.1) (K*v.2))
    (u : Anchor n D A U (X^2) F) (z : Anchor n D A Z (X^2) F) :
    (X:ℤ)^4 ∣ charge D K A U v - charge D K A Z v := by
  have eq (i : Fin 3) : (↑(X^2:ℕ):ℤ) ∣ Z i-U i := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (z.near i) (u.near i)
  have d := h.shift u eq z.precise
  rw [Rotor.Plane,z.plane,mul_zero,mul_zero,sub_zero,Nat.cast_pow,← pow_mul] at d
  exact d

theorem guard_one {t z : ℤ} (h : (X:ℤ)^2 ∣ K*a-t*z)
    (d : (X:ℤ)^2 ∣ 3*M*t*K) : (X:ℤ)^2 ∣ 3*M*K^2*a := by
  rw [show 3*M*K^2*a=3*M*K*(K*a-t*z)+3*M*t*K*z by ring]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left d _)

theorem Keys.protect (h : Keys n D A F p q K) (pr : Primes p q)
    (pk : 0 < K) (pm : 0 < M) (mx : Smooth p q X) (z : Anchor n D A U (X^2) F)
    (av : active v) (l : Fits A F L X v) (big : 3*M*K^2*L < (X:ℤ)) :
    ¬(X:ℤ)^2 ∣ M*charge D K A U v := by
  intro d
  obtain ⟨t,w⟩ := h.pick pr mx z l.1
  rw [← Nat.cast_pow] at d
  have cut : (↑(X^2:ℕ):ℤ) ∣ 3*M*t*alpha A D U := by
    rw [alpha,← mul_assoc]
    exact w.kill z d
  have m := h (mx.pow 2) z _ cut
  rw [Nat.cast_pow] at m
  have eff (x r : ℤ) (hx : |x| ≤ len v)
      (d : (↑(X^2:ℕ):ℤ) ∣ K*x-t*r) : x=0 := by
    rw [Nat.cast_pow] at d
    have dd := guard_one d m
    have px := smooth_pos pr mx
    have nz : 3*M*K^2*x=0 := by
      apply MeshSharp.zero_of_small_dvd dd
      rw [abs_mul,abs_of_pos (by positivity : 0 < 3*M*K^2)]
      apply (mul_le_mul_of_nonneg_left (hx.trans l.2) (by positivity : 0 ≤ 3*M*K^2)).trans_lt
      rw [← mul_assoc,sq (X:ℤ)]
      exact mul_lt_mul_of_pos_right big (by positivity)
    exact (mul_eq_zero.mp nz).resolve_left (by positivity)
  exact av.elim (fun x => x (eff _ _ (left _) w.left)) (fun y => y (eff _ _ (right _) w.right))

#print axioms charge_change
#print axioms Keys.protect

end
end Tunnel

end ThreeCubesResearch.QC
