import Dec30LFSufficient

/-! Dot products at projective gradient directions are fixed to higher precision. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


/-- Contact of an integral direction with the projective gradient.
The Euler equation is left intact at primes dividing the level. -/
def Touch (n : ℤ) (B : ℕ) (X V : Vec) : Prop :=
  ∀ i, (B:ℤ) ∣ n*V i - dot V X*(X i)^2

def Close (C : ℤ) (q B : ℕ) (X V : Vec) : Prop :=
  ∃ z : ℤ, (q:ℤ)*B ∣ dot V X-z ∧ |z|^3 ≤ C*sz V^3*(q:ℤ)^4

def Faces (n C : ℤ) (L : ℕ) (X : Vec) : Prop :=
  ∀ q : ℕ, q ∣ L → ∀ V : Vec, Touch n q X V → Close C q q X V

def Planes (n : ℤ) : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ X : Vec,
    (L:ℤ)^2 ∣ cube X-n ∧ Faces n C L X

omit [NeZero q] in
theorem Touch.down (h : Touch n q X V) (d : B ∣ q) : Touch n B X V :=
  fun i => (Int.natCast_dvd_natCast.mpr d).trans (h i)

omit [NeZero q] in
theorem Touch.transport (h : Touch n B X V)
    (a : (D:ℤ) = |3*n|) (nz : n ≠ 0)
    (c : FX.Mesh.congr (D*q) X Y) (d : B ∣ q)
    (f : (↑(D*q:ℕ):ℤ)^2 ∣ cube X-n) (g : (↑(D*q:ℕ):ℤ)^2 ∣ cube Y-n) :
    (q:ℤ)*B ∣ dot V X-dot V Y := by
  have r (i : Fin 3) : (↑(D*q:ℕ):ℤ) ∣ Y i-X i := by
    rw [←neg_sub]
    exact dvd_neg.mpr (c i)
  have k := second_order f g r
  rw [Nat.cast_mul] at k
  have l (i : Fin 3) : (B:ℤ)*(D*q:ℤ) ∣ (n*V i-dot V X*(X i)^2)*(X i-Y i) := by
    exact mul_dvd_mul (h i) (by simpa only [Nat.cast_mul] using c i)
  have t : (B:ℤ)*(D*q:ℤ) ∣ 3*n*(dot V X-dot V Y) := by
    have b : (B:ℤ)*(D*q:ℤ) ∣ 3*polar (X-Y) X :=
      by
        rw [sq] at k
        exact (mul_dvd_mul ((Int.natCast_dvd_natCast.mpr d).trans
          (dvd_mul_left _ (D:ℤ))) (dvd_refl ((D:ℤ)*q))).trans k
    have e := dvd_add (dvd_mul_of_dvd_right b (dot V X))
      (dvd_mul_of_dvd_right (dvd_add (dvd_add (l 0) (l 1)) (l 2)) 3)
    rw [show 3*n*(dot V X-dot V Y) = dot V X*(3*polar (X-Y) X)+
      3*(((n*V 0-dot V X*(X 0)^2)*(X 0-Y 0)+(n*V 1-dot V X*(X 1)^2)*(X 1-Y 1))+
        (n*V 2-dot V X*(X 2)^2)*(X 2-Y 2)) by simp only [dot,polar,Pi.sub_apply]; ring]
    exact e
  rw [show (B:ℤ)*(D*q:ℤ) = |3*n| *((q:ℤ)*B) by rw [a];ring,
      ←abs_of_nonneg (by positivity : 0 ≤ (q:ℤ)*B),←abs_mul] at t
  exact (mul_dvd_mul_iff_left (by exact mul_ne_zero (by decide : (3:ℤ) ≠ 0) nz)).mp
    ((abs_dvd ..).mp t)

#print axioms Touch.transport

end
end ThreeCubesResearch.LF
