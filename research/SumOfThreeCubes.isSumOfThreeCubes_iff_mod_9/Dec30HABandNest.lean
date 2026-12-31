import Dec30HABandRound

/-! Simultaneous approximation with the prescribed divisor retained. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}


def reach (m k : ℕ) := Torus.scale m * 3 + (k+1)

theorem nest (m : ℕ) (Z : ℕ → ℤ) (mp : 0 < M) (v : 2*M+1 ≤ N)
    (g : 4*m+4 ≤ N) (p : Insert M N k a) :
    ∃ u h w, Stage M N (reach m k) u h w ∧ a ∣ h ∧
      ∀ i < m, ∃ y : ℤ, (N:ℤ)^(2*reach m k) ∣ y-w*h*Z i ∧
        |y| ≤ (N:ℤ)^(2*reach m k-20*u-1) := by
  let R := Torus.scale m * 3
  obtain ⟨u,h,w,s,d,lo,hi,c,nz,b,f⟩ :=
    Torus.solve M N R (fun i => quotient N (k+1) a (Z i)) v mp (range m)
      (by simpa using g) (by decide : 0 < 3) (by simp [R])
  obtain ⟨l,t,u'⟩ := pad mp (by omega) p s d lo hi c nz b
  refine ⟨u,_,w,u',(dvd_mul_right a h).trans (dvd_mul_left _ _),?_⟩
  intro i e
  obtain ⟨z,dv,s'⟩ := f i (mem_range.mpr e)
  exact round (by omega) s d hi b t dv s'

#print axioms nest

end Band

end
end ThreeCubesResearch.HA
