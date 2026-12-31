import Dec30HABandExclusion
import Dec29RootBarrierLevel

/-! Descent through a common rational center. Individual small hits on progressions suffice for the lower bound, while the stronger estimate only applies to the cheapest row. -/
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

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


theorem outside (f : RootBarrier.Fixed n D A M T) (gp : 0 < g) (co : M.Coprime g) :
    Same g (D • T g) A := by
  let r := g^M.totient
  have rp : 0 < r := Nat.pow_pos gp
  have d : g ∣ r := dvd_pow_self _ (Nat.totient_pos.mpr f.pos).ne'
  obtain ⟨j,e⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ r from rp)).mp
    (Nat.ModEq.pow_totient co.symm).symm
  have b : r=1+M*j := by omega
  intro i
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  change (g:ℤ) ∣ D*T g i-A i
  rw [show D*T g i-A i=D*T r i-A i-D*(T r i-T g i) by ring]
  exact dvd_sub ((Int.natCast_dvd_natCast.mpr d).trans (f.over rp dvd_rfl ⟨j,b⟩ i))
    (dvd_mul_of_dvd_right (f.row.compatible _ _ gp rp d i) _)

theorem integral {D : ℤ} {A : Vec} {M : ℕ} (f : ∀ i < m, RootBarrier.Fixed n D A M (P i)) (nz : D ≠ 0)
    (nc : ∀ z : ℤ, z^3 ≠ n) (s : 0 < m) (v : ∀ i < m, Mild n (P i))
    (cov : Covers n P m (Torus.scale m)) :
    ∀ i, D ∣ A i := by
  by_cases u : D.natAbs=1
  · exact fun i => (Int.isUnit_iff.mpr (by simpa using Int.natAbs_eq_iff.mp u)).dvd
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd u
  have d := Int.natCast_dvd.mpr dv
  obtain ⟨e,he⟩ := Int.natCast_dvd.mpr dv
  have ne : e ≠ 0 := fun h => nz (by rw [he,h,mul_zero])
  have mp := (f 0 s).pos
  have g : ∀ l, ∃ t, A l=(p:ℤ)*t := by
    intro l
    by_contra bad
    have y : Centered n M p m P := fun i h =>
      ⟨D,A,l,(f i h).row,nz,(f i h).level,d,bad,fun _ => outside (f i h)⟩
    exact excludes y nc hp mp s (fun i h => (v i h).gentle mp hp) cov
  choose U y using g
  have c := integral (A:=U) (M:=M*p) (fun i h => (f i h).divide hp.pos he y) ne nc s v cov
  intro i
  rw [he,y]
  exact mul_dvd_mul_left _ (c i)
termination_by D.natAbs
decreasing_by
  rw [he,Int.natAbs_mul,Int.natAbs_natCast]
  have := hp.one_lt
  have : 0 < e.natAbs := Int.natAbs_pos.mpr ne
  nlinarith

#print axioms outside
#print axioms integral

end Band

end
end ThreeCubesResearch.HA
