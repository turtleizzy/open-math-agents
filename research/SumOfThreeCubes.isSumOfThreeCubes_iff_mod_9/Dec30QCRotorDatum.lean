import Dec30QCRotorPass

/-! Choosing the projected direction after fixing the precision factor independently of the dynamical multiplier. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
attribute [local instance] sixSize
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


theorem datum (f : Row n F) (ss : Slow 1 3 F) (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (Q : ℕ) (hQ : 0 < Q) (i : Fin 3) : ∃ m N : ℕ, ∀ Y R : ℕ, N < R → Y=Q*R →
    Free P (Y^4) → ∃ U : Vec, Anchor n D A U (Y^2) F ∧
      ∃ s : ℤ, s ≠ 0 ∧ (|s| ≤ (R:ℤ)^2 ∨ |s| ≤ (m:ℤ)*(Q*Y)) ∧
        (↑(Y^2:ℕ):ℤ) ∣ s*factor A i*(A-D • U) i^5 := by
  obtain ⟨C,J,b⟩ := Budget.exists ss D A Q
  obtain ⟨m,hm,K,u⟩ := Input.rigid P C b.nonneg
  refine ⟨m,max J K,?_⟩
  intro Y R big py fr
  have hr := Nat.zero_lt_of_lt big
  have ry : R ≤ Y := by rw [py]; exact Nat.le_mul_of_pos_left _ hQ
  have hy : 0 < Y := hr.trans_le ry
  have ky : K < Y := ((le_max_right _ _).trans_lt big).trans_le ry
  have jy : J < Y^2 := ((le_max_left _ _).trans_lt big).trans_le
    (ry.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  obtain ⟨U,a⟩ := anchor f b (P.prime 0) (cp 0) (B:=Y^2) (by positivity)
  have e : (↑(Y^2:ℕ):ℤ) = (R:ℤ)*(Q*Y) := by rw [py]; push_cast; ring
  obtain ⟨t,x,y,ht,st,sx,sy,dx,dy⟩ := RootBarrier.grid (by positivity) (by positivity) e
    (RootBarrier.slope A U 1) (RootBarrier.slope A U 2)
  have h : Pick A U (Y^2) t x y := ⟨dx,dy⟩
  have d : (↑(Y^2:ℕ):ℤ) ∣ (m:ℤ)*Cost D A x y U := by
    rw [Nat.cast_pow]
    exact (pow_dvd_pow _ (by decide : 2 ≤ 4)).trans
      (u ky fr (h.input a f cp fr b jy sx sy))
  have l := MeshSharp.cube_of_anchor (cp 0) (see f) (P.prime 0)
  obtain ⟨s,hs,k,r⟩ := h.resid a l i ht (by exact_mod_cast hm) d
  exact ⟨U,a,s,hs,k.imp (fun p => p.trans st) (fun p =>
    p.trans (mul_le_mul_of_nonneg_left (max_le sx sy) (Int.natCast_nonneg _))),r⟩

#print axioms datum

end
end Rotor

end ThreeCubesResearch.QC
