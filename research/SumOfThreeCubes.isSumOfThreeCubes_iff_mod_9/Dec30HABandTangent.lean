import Dec30HABandStage

/-! At a fixed pole depth, one sufficiently small hit forces tangency. Subquadratic growth along each such progression suffices. -/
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


def Gentle (n : ℤ) (M p : ℕ) (T : ℕ → Vec) :=
  ∀ B : ℕ, (∃ j : ℕ, B=p^j) → ∀ C : ℤ, 0 < C →
    ∃ g : ℕ, 0 < g ∧ M.Coprime g ∧ ∃ X, Hit n T (g*B) X ∧ C*(1+sz X) < (g:ℤ)^2

theorem plane (a : Center n D A M p l T) (v : Gentle n M p T) (pr : p.Prime)
    (e : B=p^k) : (B:ℤ) ∣ polar (offset D A (T B)) A := by
  obtain ⟨g,gp,co,X,f,t⟩ := v B ⟨k,e⟩ _ (fee_pos D A l)
  have bp : 0 < B := e ▸ Nat.pow_pos pr.pos
  obtain ⟨j,y⟩ := a.classes gp co bp f
  have d : (g:ℤ) ∣ ((g*B:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right ..)
  have m : (g:ℤ)^2 ∣ cube A - n*D^3 := by rw [a.level,sub_self];exact dvd_zero _
  have u : (g:ℤ)^2 ∣ cube (D • X) - n*D^3 := by
    rw [Stride.cube_scale,mul_comm n (D^3),←mul_sub]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd d 2).trans f.target) _
  have c := second_order m u (fun i => (j i).symm.dvd)
  have b : polar (offset D A X) A = 0 := by
    by_contra nz
    have w := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide : (3:ℤ)≠0) nz))
      ((dvd_abs ..).mpr c)
    have z : sz (offset D A X) ≤ (1+sz A+|D|)*(1+sz X) := by
      apply (sub_sz _ _).trans
      rw [sc_sz]
      nlinarith only [sz_nonneg X,mul_nonneg (sz_nonneg A) (sz_nonneg X),abs_nonneg D]
    apply t.not_ge
    have m' := mul_le_mul (cost_ge A l).2.1 z (sz_nonneg _)
      (Port.cost_pos A l).le
    exact w.trans ((polar_size A _).trans (m'.trans_eq (by unfold fee;ring)))
  have s : Same B (offset D A X) (offset D A (T B)) :=
    fun i => (Int.ModEq.refl (A i)).sub ((y i).mul_left D)
  have d' := (polar_mod s (U:=A) (V:=A) (fun _ => Int.ModEq.refl _)).dvd
  rwa [b,sub_zero] at d'

theorem center_mark (a : Center n D A M p l T) (v : Gentle n M p T) (pr : p.Prime)
    (e : Q=p^k) : ∃ x y z, Mark n D A (T (Q*Q)) l Q x y z := by
  have qp : 0 < Q := e ▸ Nat.pow_pos pr.pos
  have d : Q*Q=p^(k+k) := by rw [e,pow_add]
  refine mark (k:=k+k) a.level qp ?_ (plane a v pr d) ?_ ?_
  · exact (dvd_pow_self _ (by decide : 2≠0)).trans (a.row.precise _ (Nat.mul_pos qp qp))
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,d]
    exact (pr.coprime_iff_not_dvd.mpr (fun y => a.unit (Int.natCast_dvd.mpr y))).pow_left _
  rw [d,Nat.cast_pow]
  exact pow_dvd_pow_of_dvd a.pole _

#print axioms plane
#print axioms center_mark


end Band

end
end ThreeCubesResearch.HA
