import Dec30QCReturnTrack

/-! A loss of one further digit of gradient agreement forces the recovered rational points to be distinct. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Touch.cop (h : Touch n t p b W v U P E) (hp : p.Prime) (j : ℕ) :
    IsCoprime ((p:ℤ)^j) E := by
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
  exact fun d => h.unit (Int.natCast_dvd.mpr d)

theorem cross_grad (W A : Vec) (x : ℤ) :
    cross W (Grad (x • A))=x^2 • cross W (Grad A) := by
  ext j
  fin_cases j <;> simp [Grad,cross] <;> ring

theorem Center.cross_zero (g : Center n t W A D) : cross W (Grad A)=0 := by
  obtain ⟨x,_,k⟩ := g.direction
  rw [k]
  ext j
  fin_cases j <;> simp [cross] <;> ring

theorem Touch.distinct (h : Touch n t p b W v U P E) (hp : p.Prime)
    (a : Center n t W A D) (k : ¬ Track p (b+1) W U) : D • P ≠ E • A := by
  intro z
  have w := congrArg (fun V => cross W (Grad V)) z
  rw [cross_grad,cross_grad,a.cross_zero,smul_zero] at w
  have x : cross W (Grad P)=0 := by
    ext j
    exact (mul_eq_zero.mp (show D^2*cross W (Grad P) j=0 from congrFun w j)).resolve_left
      (pow_ne_zero _ a.dn)
  apply k
  have g := h.close.grad.cross W
  rw [x,cross_grad] at g
  apply Near.of_dvd
  intro j
  rw [Pi.zero_apply,sub_zero]
  have c : IsCoprime ((p:ℤ)^(b+1)) (E^2) := (h.cop hp _).pow_right
  apply c.dvd_of_dvd_mul_left
  simpa using g.symm.dvd j

theorem Touch.tangent_plane (h : Touch n t p b W v U P E) (a : Center n t W A D) :
    polar (D • P-E • A) A=0 := by
  apply a.normal
  rw [show dot W (D • P-E • A)=D*dot W P-E*dot W A by simp [dot];ring,
    h.plane,a.plane]
  ring

theorem Near.chord (e : Near p i A (D • U)) (f : Near p i P (E • U)) :
    ∀ j, (p:ℤ)^i ∣ (D • P-E • A) j := by
  have g := f.scale D
  rw [smul_smul,mul_comm,← smul_smul] at g
  exact (g.trans (e.scale E).symm).dvd

#print axioms Touch.distinct
#print axioms Touch.tangent_plane
#print axioms Near.chord

end
end Return

end ThreeCubesResearch.QC
