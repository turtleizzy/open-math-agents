import Dec30LBJoin

/-! Returning a pair of coefficients to two independent congruence vectors. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {u v g : ℤ}

def lifted (W U V : Vec) (d : ℕ) (z u v : ℤ) :=
  z • W + ((d:ℤ)*u) • U + ((d:ℤ)*v) • V

def liftCoef (b d : ℕ) (g a : ℤ) := ((d:ℤ)*g*a)%b

theorem lift_ok (f : Profile M P) (h : 0 < q) (hn : 0 < N) (hd : 0 < d) (w : along P (q*d) W)
    (i : along P q U) (j : along P q V) (p : b.Coprime d) (e : b ∣ N)
    (l : Coordinates W U V (P (q*N)) q c a x y)
    (s : (b:ℤ) ∣ u - g*x) (t : (b:ℤ) ∣ v - g*y) :
    along P (q*b*d) (lifted W U V d (liftCoef b d g a) u v) := by
  apply join f _ _ h p (Nat.pos_of_dvd_of_pos e hn) hd
  · apply mix (t₀:=(d:ℤ)*g) f l (along.descend f w (dvd_mul_right ..) (Nat.mul_pos h hd)) i j e h hn
    · apply Int.modEq_iff_dvd.mp
      unfold Int.ModEq liftCoef; rw [Int.emod_emod]
    · rw [mul_assoc,←mul_sub]; exact dvd_mul_of_dvd_right s _
    · rw [mul_assoc,←mul_sub]; exact dvd_mul_of_dvd_right t _
  exact ((w.mul _).add (along.deeper f i (dvd_mul_right ..) h hd)).add
    (along.deeper f j (dvd_mul_right ..) h hd)

theorem scaled_ok (f : Profile M P) (w : along P (q*d) W) (b : ℕ) (hq : 0 < q*d) (hb : 0 < b) :
    along P (q*b*d) ((b:ℤ) • W) := by
  rw [mul_right_comm];exact along.raise f w _ hq hb

theorem cross_ne (ne : det W U V ≠ 0) (b0 : 0 < b) (d0 : 0 < d)
    (nz : u ≠ 0 ∨ v ≠ 0) :
    cross ((b:ℤ) • W) (lifted W U V d z u v) ≠ 0 := by
  intro e
  have l (T) : det ((b:ℤ) • W) (lifted W U V d z u v) T = 0 := by
    rw [det,e];simp [dot]
  rcases nz with a|a
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity : (b:ℤ) ≠ 0)
      (by positivity : (d:ℤ) ≠ 0)) a) ne
    exact (show (b:ℤ)*d*u*det W U V =
      det ((b:ℤ) • W) (lifted W U V d z u v) V by simp [lifted,det,cross,dot];ring).trans (l V)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity : (b:ℤ) ≠ 0)
    (by positivity : (d:ℤ) ≠ 0)) a) ne
  exact (show (b:ℤ)*d*v*det W U V =
      -det ((b:ℤ) • W) (lifted W U V d z u v) U by simp [lifted,det,cross,dot];ring).trans
    (by rw [l,neg_zero])

#print axioms lift_ok
#print axioms cross_ne

end
end ThreeCubesResearch.LB
