import Dec30QCPatchNormal

/-! At a denominator prime a gradient vector parallel to the center normal has a large first coordinate. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

structure Pole (n D : ℤ) (A U : Vec) (p B : ℕ) : Prop where
  pr : p.Prime
  e : ∃ j : ℕ, B=p^j
  dp : (p:ℤ) ∣ D
  red : Axes.Reduced D A
  top : cube A=n*D^3
  dn : D ≠ 0
  nn : n ≠ 0
  nz : A 0 ≠ 0
  val : (B:ℤ) ∣ cube U-n
  plane : polar (A-D • U) A=0

theorem Pole.bp (h : Pole n D A U p B) : 0 < B := by
  obtain ⟨j,e⟩ := h.e
  rw [e]
  exact pow_pos h.pr.pos _

theorem Pole.dot (h : Pole n D A U p B) : polar U A=n*D^2 := by
  have e := h.plane
  have w := h.top
  apply mul_left_cancel₀ h.dn
  simp only [polar,cube,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e w ⊢
  linear_combination w-e

theorem Pole.cop (h : Pole n D A U p B) (u : ¬(p:ℤ) ∣ z) :
    IsCoprime (B:ℤ) z := by
  obtain ⟨j,e⟩ := h.e
  rw [e,Nat.cast_pow]
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,h.pr.coprime_iff_not_dvd]
  exact fun d => u (Int.natCast_dvd.mpr d)

theorem Pole.at_grad (h : Pole n D A U p B) (f : ∀ i, (B:ℤ) ∣ v i-c*(U i)^2) :
    (B:ℤ) ∣ Stride.dot U v-c*n := by
  have a := Seven.dot_dvd (X:=v-c • Grad U) U f
  rw [show Stride.dot U v-c*n=Stride.dot U (v-c • Grad U)+c*(cube U-n) by
    simp [Stride.dot,Grad,cube];ring]
  exact dvd_add a (dvd_mul_of_dvd_right h.val c)

theorem Pole.axial (h : Pole n D A U p B) (l : Seven.parallel B v U)
    (a : ∀ i, gap A v i=0) : ∀ i, (B:ℤ) ∣ n*v i := by
  obtain ⟨c,f⟩ := l
  obtain ⟨i,z⟩ := h.red _ h.pr h.dp
  have u : ¬(p:ℤ) ∣ A i^2-D^2*U i^2 := by
    intro d
    exact z ((Nat.prime_iff_prime_int.mp h.pr).dvd_of_dvd_pow
      ((dvd_sub_left (dvd_mul_of_dvd_left (dvd_pow h.dp (by decide : (2:ℕ)≠0)) _)).mp d))
  have e : v i*(n*D^2) = A i^2*Stride.dot U v := by
    rw [← h.dot]
    unfold polar Stride.dot
    linear_combination U 0*gap_rel a h.nz i 0+U 1*gap_rel a h.nz i 1+U 2*gap_rel a h.nz i 2
  have m : (B:ℤ) ∣ c*n := by
    apply (h.cop u).dvd_of_dvd_mul_right
    rw [show c*n*(A i^2-D^2*U i^2)=
      (v i-c*U i^2)*(n*D^2)-A i^2*(Stride.dot U v-c*n) by linear_combination -e]
    exact dvd_sub (dvd_mul_of_dvd_left (f i) _) (dvd_mul_of_dvd_right (h.at_grad f) _)
  intro j
  rw [show n*v j=n*(v j-c*U j^2)+(c*n)*U j^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_right (f j) _) (dvd_mul_of_dvd_left m _)

theorem Pole.nonzero (h : Pole n D A U p B) (l : Seven.parallel B v U) (w : v ≠ 0)
    (s : 2*n^2*|v 0| ≤ A 0^2*B) :
    ∃ i, gap A v i ≠ 0 := by
  by_contra! bad
  obtain ⟨V,e⟩ := normal h.red h.top h.nz
  exact w (gap_zero bad (h.axial l bad) e h.bp h.nz h.nn s)

#print axioms Pole.nonzero

end
end Patch

end ThreeCubesResearch.QC
