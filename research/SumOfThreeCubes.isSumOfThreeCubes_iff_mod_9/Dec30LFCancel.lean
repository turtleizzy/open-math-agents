import Dec30LFTransversal

/-! A primitive contact takes every exact perpendicular to a modular tangent vector after scaling by n. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


theorem Prim.ne (v : Prim V) : V ≠ 0 := by
  intro h
  exact v 2 Nat.prime_two (by simp [h])

theorem Prim.cancel (v : Prim V) (k : ∀ i, (B:ℤ) ∣ z*V i) : (B:ℤ) ∣ z := by
  let g : ℤ := Int.gcd (V 0) (V 1)
  have h : Int.gcd g (V 2)=1 := by
    by_contra e
    obtain ⟨p,u,d⟩ := Nat.exists_prime_and_dvd e
    have b := Int.natCast_dvd_natCast.mpr d
    have l : (p:ℤ) ∣ g := b.trans (Int.gcd_dvd_left _ _)
    apply v p u
    intro i
    fin_cases i
    · exact l.trans (Int.gcd_dvd_left _ _)
    · exact l.trans (Int.gcd_dvd_right _ _)
    exact b.trans (Int.gcd_dvd_right _ _)
  have gcd_step (x y : ℤ) (a : (B:ℤ) ∣ z*x) (b : (B:ℤ) ∣ z*y) :
      (B:ℤ) ∣ z*(Int.gcd x y:ℤ) := by
    rw [Int.gcd_eq_gcd_ab,mul_add,←mul_assoc,←mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  have e : (B:ℤ) ∣ z*(Int.gcd g (V 2):ℤ) := gcd_step _ _ (gcd_step _ _ (k 0) (k 1)) (k 2)
  simpa [h] using e

theorem Touch.polar (h : Touch n B X V) (v : Prim V) (s : dot V W=0) :
    (B:ℤ) ∣ n*Stride.polar W X := by
  have k (i : Fin 3) := dvd_mul_of_dvd_left (h i) (W i)
  have e : (B:ℤ) ∣ dot V X*Stride.polar W X := by
    rw [show dot V X*Stride.polar W X = n*dot V W -
        ((n*V 0-dot V X*(X 0)^2)*W 0+(n*V 1-dot V X*(X 1)^2)*W 1+
          (n*V 2-dot V X*(X 2)^2)*W 2) by unfold dot Stride.polar;ring,s,mul_zero,zero_sub]
    exact dvd_neg.mpr (dvd_add (dvd_add (k 0) (k 1)) (k 2))
  apply v.cancel
  intro i
  rw [show n*Stride.polar W X*V i = (n*V i-dot V X*(X i)^2)*Stride.polar W X+
    dot V X*Stride.polar W X*(X i)^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left (h i) _) (dvd_mul_of_dvd_left e _)

#print axioms Prim.cancel
#print axioms Touch.polar

end
end ThreeCubesResearch.LF
