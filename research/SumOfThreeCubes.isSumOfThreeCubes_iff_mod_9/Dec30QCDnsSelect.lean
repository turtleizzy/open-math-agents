import Dec30QCDnsMark

/-! Select large primitive data and vary the first coordinate by any multiple of the period. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

theorem make_mark (nz : n ≠ 0) (hm : M ≠ 0) (hn : IsCoprime (M:ℤ) (630*n))
    (hk : IsCoprime (M:ℤ) k) (L : ℕ) :
    ∃ u v : ℤ, (L:ℤ) < u ∧ 0 < v ∧ Mark n k u v M := by
  obtain ⟨x,y,g⟩ := prescribed hm hn hk
  obtain ⟨b,i,c,_⟩ := Sft.seed n 0
  obtain ⟨r,p,q⟩ := blend x 1 (tight_cop hn)
  obtain ⟨s,l,m⟩ := blend y b (tight_cop hn)
  have w := (norm_congr n p l).trans g
  obtain ⟨u,v,hu,hv,hc,h₁,h₂⟩ := primitive (mesh_pos nz hm) (admiss_pair hn hk q w) L
  exact ⟨u,v,hu,hv,hc,(h₁.of_dvd (dvd_mul_right (tight n) (M:ℤ))).trans q,
    (norm_congr n (h₁.of_dvd (dvd_mul_left (M:ℤ) (tight n))) (h₂.of_dvd (dvd_mul_left (M:ℤ) (tight n)))).trans w,
    ⟨b,i,c,(h₂.of_dvd (dvd_mul_right (tight n) (M:ℤ))).trans m⟩⟩

theorem Mark.move (q : Mark n k u v M) (g : mesh n M ∣ w) (a : v ∣ w) (c : ℤ) :
    Mark n k (u+c*w) v M := by
  have r : u+c*w ≡ u [ZMOD mesh n M] := Int.modEq_iff_dvd.mpr
    (by simpa using dvd_neg.mpr (dvd_mul_of_dvd_right g c))
  have p : IsCoprime (u+c*w) v := (transfer_coprime q.cop.symm
    (show v ∣ u-(u+c*w) by simpa using dvd_neg.mpr (dvd_mul_of_dvd_right a c))).symm
  exact ⟨p,(r.of_dvd (dvd_mul_right (tight n) (M:ℤ))).trans q.unit,
    (norm_congr n (r.of_dvd (dvd_mul_left (M:ℤ) (tight n))) (Int.ModEq.refl _)).trans q.prescribed,q.start⟩

#print axioms make_mark
#print axioms Mark.move

end Dns

end ThreeCubesResearch.QC
