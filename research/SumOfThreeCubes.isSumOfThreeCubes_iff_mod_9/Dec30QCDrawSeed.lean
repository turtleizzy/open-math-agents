import Dec30QCDrawHensel

/-! Lifting both normalized squares and then rescaling by the cubic level. -/
namespace ThreeCubesResearch.QC

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

namespace Draw

variable {q : ℕ} {a b D H L : ℤ} {u v n : Vec}

variable {m c M B x y z d t : ℤ}

def Aligned (Q c a b : ℤ) (X : Vec) :=
  c^2*X 0^2 ≡ a*X 2^2 [ZMOD Q] ∧ c^2*X 1^2 ≡ b*X 2^2 [ZMOD Q]

structure Seed (m c B M a b x y z d : ℤ) : Prop where
  xx : c^2*x^2 ≡ a*z^2 [ZMOD B^3*M]
  yy : c^2*y^2 ≡ b*z^2 [ZMOD B^3*M]
  hit : m*d^3 ≡ x^3+y^3+z^3 [ZMOD B^2*M]
  dx : Supply (B*M) B (2*c^2*x)
  dy : Supply (B*M) B (2*c^2*y)
  scale : Supply M B (3*m*d^2)
  cp : IsCoprime d M

theorem inverse {Q : ℤ} (h : IsCoprime d Q) :
    ∃ r : ℤ, r*d ≡ 1 [ZMOD Q] := by
  obtain ⟨r,s,e⟩ := h
  exact ⟨r,Int.modEq_iff_dvd.mpr ⟨s,by linear_combination -e⟩⟩

theorem coprime_of_same {Q : ℤ} (cp : IsCoprime d Q)
    (e : d ≡ t [ZMOD Q]) : IsCoprime t Q := by
  obtain ⟨r,s,z⟩ := cp
  obtain ⟨u,h⟩ := e.dvd
  exact ⟨r,s-r*u,by linear_combination z+r*h⟩

theorem Seed.build (h : Seed m c B M a b x y z d) (k : ℕ) :
    ∃ X : Vec, m ≡ cube X [ZMOD M^k] ∧ Aligned (M^k) c a b X := by
  have e : B^2*(B*M)=B^3*M := by ring
  obtain ⟨U,ux,u⟩ := square h.dx (e.symm ▸ h.xx) k
  obtain ⟨V,vy,v⟩ := square h.dy (e.symm ▸ h.yy) k
  rw [show B*(B*M)=B^2*M by ring] at ux vy
  have j := h.hit.trans (((ux.pow 3).add (vy.pow 3)).add_right (z^3))
  obtain ⟨r,dr,f⟩ := Draw.scale h.scale j k
  have co := coprime_of_same h.cp (dr.of_dvd (dvd_mul_left _ _))
  obtain ⟨i,hi⟩ := inverse (show IsCoprime r (M^k) from co.pow_right)
  have z1 : m*(i*r)^3 ≡ m [ZMOD M^k] := by simpa using (hi.pow 3).mul_left m
  refine ⟨![i*U,i*V,i*z],?_,?_,?_⟩
  · apply z1.symm.trans
    rw [show m*(i*r)^3=i^3*(m*r^3) by ring,
      show cube ![i*U,i*V,i*z]=i^3*(U^3+V^3+z^3) by simp [cube];ring]
    exact f.mul_left _
  · change c^2*(i*U)^2 ≡ a*(i*z)^2 [ZMOD M^k]
    rw [show c^2*(i*U)^2=i^2*(c^2*U^2) by ring,
      show a*(i*z)^2=i^2*(a*z^2) by ring]
    exact (u.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) k)).mul_left _
  · change c^2*(i*V)^2 ≡ b*(i*z)^2 [ZMOD M^k]
    rw [show c^2*(i*V)^2=i^2*(c^2*V^2) by ring,
      show b*(i*z)^2=i^2*(b*z^2) by ring]
    exact (v.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) k)).mul_left _

#print axioms Seed.build

end Draw

end ThreeCubesResearch.QC
