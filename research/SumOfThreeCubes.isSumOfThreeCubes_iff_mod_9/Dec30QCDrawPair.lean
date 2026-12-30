import Dec30QCDrawSeed

/-! An elementary patching step for derivatives and normalized coordinates. -/
namespace ThreeCubesResearch.QC

namespace Draw

variable {B x y a z G : ℤ}

theorem pair_crt (cp : IsCoprime B G) (x y : ℤ) :
    ∃ t, x ≡ t [ZMOD B] ∧ y ≡ t [ZMOD G] := by
  obtain ⟨r,s,e⟩ := cp
  refine ⟨s*G*x+r*B*y,Int.modEq_iff_dvd.mpr ⟨r*(y-x),?_⟩,
    Int.modEq_iff_dvd.mpr ⟨s*(x-y),?_⟩⟩
  · linear_combination x*e
  · linear_combination y*e

theorem merge_pair (cp : IsCoprime B G)
    (e : x ≡ y [ZMOD B]) (t : x ≡ y [ZMOD G]) :
    x ≡ y [ZMOD B*G] :=
  Int.modEq_iff_dvd.mpr (cp.mul_dvd e.dvd t.dvd)

theorem reserve (cp : IsCoprime y G) (dv : x ∣ B) (e : x ≡ y [ZMOD B^4]) :
    Supply (B*(B*G)) B y := by
  obtain ⟨u,h⟩ := dv
  obtain ⟨w,t⟩ := (e.of_dvd (pow_dvd_pow _ (by decide : 3 ≤ 4))).dvd
  obtain ⟨r,s,j⟩ := cp
  refine ⟨r*B+s*G*u,-s*w*u,?_⟩
  linear_combination B*j-s*G*h+s*G*u*t

theorem merge_square {w c t : ℤ} (cp : IsCoprime B G)
    (r : t^2 ≡ a [ZMOD B^4]) (e : t ≡ x [ZMOD B^4]) (j : c ≡ z [ZMOD B^4])
    (s : c^2*y^2 ≡ a*w^2 [ZMOD G]) (f : y ≡ x [ZMOD G]) (k : w ≡ z [ZMOD G]) :
    c^2*x^2 ≡ a*z^2 [ZMOD B^3*(B*G)] := by
  rw [show B^3*(B*G)=B^4*G by ring]
  apply merge_pair cp.pow_left
  · apply ((e.pow 2).symm.mul_left (c^2)).trans
    rw [mul_comm (c^2)]
    exact r.mul (j.pow 2)
  exact ((f.pow 2).symm.mul_left _).trans (s.trans ((k.pow 2).mul_left _))

theorem reserve_scale {m d : ℤ} (cp : IsCoprime d (B*G)) (dv : 3*m ∣ B) :
    Supply (B*G) B (3*m*d^2) := by
  have j : Supply (B*G) B (3*m) := by
    obtain ⟨v,hv⟩ := dv
    exact ⟨v,0,by rw [zero_mul,add_zero,mul_comm v]; exact hv.symm⟩
  exact j.left (cp.of_mul_right_left.mul_right cp).pow_left

#print axioms reserve
#print axioms reserve_scale
#print axioms merge_square

end Draw

end ThreeCubesResearch.QC
