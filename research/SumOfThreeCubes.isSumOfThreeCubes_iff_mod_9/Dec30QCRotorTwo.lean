import Dec30QCRotorIdentify
import Dec29FXMeshRemove

/-! Two rational local centers satisfy mutual tangency and agree at a noncube level. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


variable {E : ℤ} {R : Vec}

theorem one_tangent (f : Row n F) (s : Slow 1 3 F)
    (hp : p.Prime) (hq : q.Prime)
    (cp : MeshSharp.AtPrime F p D A) (cq : MeshSharp.AtPrime F q E R) :
    polar (E • A-D • R) A = 0 := by
  obtain ⟨K,N,b⟩ := Budget.exists s D A 1
  apply MeshSharp.zero_of_all_powers hq
  intro k
  obtain ⟨U,a⟩ := anchor f b hp cp (pow_pos hq.pos k)
  have d : ∀ i, (q:ℤ)^k ∣ (R-E • U) i := by
    intro i
    change (q:ℤ)^k ∣ R i-E*U i
    rw [show R i-E*U i=R i-E*F (q^k) i-E*(U i-F (q^k) i) by ring]
    have h := a.near i
    rw [Nat.cast_pow] at h
    exact dvd_sub (cq k i) (dvd_mul_of_dvd_right h _)
  have e : (q:ℤ)^k ∣ polar (R-E • U) A := by
    have h := Seven.dot_dvd (Grad A) d
    convert h using 1
    unfold Grad dot polar
    ring
  have ha := a.plane
  rw [show polar (E • A-D • R) A = -D * polar (R-E • U) A by
    simp only [polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
    linear_combination E*ha]
  exact dvd_mul_of_dvd_right e _

theorem two_tangent (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (en : E ≠ 0)
    (e : cube A=n*D^3) (u : cube R=n*E^3)
    (h : polar (E • A-D • R) A = 0) (k : polar (D • R-E • A) R = 0) :
    E • A = D • R := by
  let W := E • A-D • R
  have g : polar W (E • A) = 0 := by
    simp only [W,polar,Pi.smul_apply,smul_eq_mul] at h ⊢
    linear_combination E^2*h
  have t : (0:ℤ) ∣ 1*polar W R := by
    rw [zero_dvd_iff,one_mul]
    simp only [W,polar,Pi.sub_apply] at k ⊢
    linear_combination -k
  have l : cube (E • A)=n*E^3*D^3 := by rw [MeshSharp.cube_scale,e]; ring
  have l' : cube (E • A)=n*(E*D)^3 := by rw [l]; ring
  have nz : cube (E • A) ≠ 0 := by
    rw [l']
    simpa [eq_comm] using nocube_scale nc (mul_ne_zero en dn) 0
  have ne (z : ℤ) : cube (E • A)-z^3 ≠ 0 :=
    sub_ne_zero.mpr (fun h => nocube_scale nc (mul_ne_zero en dn) z (h.symm.trans l'))
  apply sub_eq_zero.mp
  ext i
  have d := Block.eliminate (M:=0) (W:=W) rfl l g (by simp [u]) t i
  have c : Block.coeff (E • A) i ≠ 0 :=
    mul_ne_zero (mul_ne_zero nz (ne _)) (ne _)
  simp only [Nat.cast_zero,zero_dvd_iff,one_mul] at d
  change W i = 0
  by_contra bad
  exact pow_ne_zero 5 bad ((mul_eq_zero.mp d).resolve_left c)

#print axioms one_tangent
#print axioms two_tangent

end
end Rotor

end ThreeCubesResearch.QC
