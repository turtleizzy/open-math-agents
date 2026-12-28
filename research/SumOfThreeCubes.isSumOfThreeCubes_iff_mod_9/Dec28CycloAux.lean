import Dec28CycloLinear

/-! The auxiliary integer simultaneously has bounded square growth and a prescribed cubic residue. -/
namespace ThreeCubesResearch.CycloGap

def H (D p r c z : ℤ) := c*r^2+z*D^2*p
def U (D p r k t : ℤ) := D^2*p*k*r*t
def V (P D p r a b c : ℤ) :=
  (-D^2*a)*p*r+(c*P*D-D^2*b)*p*r^2+(c*P^2)*r^2

variable {P D p r W a b c z K t N : ℤ}

theorem residue (d : p∣r^3-N) (c z D : ℤ) :
    p∣H D p r c z^3-c^3*N^2 := by
  have e : H D p r c z ≡ c*r^2 [ZMOD p] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨z*D^2,by unfold H;ring⟩)
  have u : r^3 ≡ N [ZMOD p] := Int.ModEq.symm (Int.modEq_iff_dvd.mpr d)
  have v := (u.pow 2).mul_left (c^3)
  rw [show c^3*(r^3)^2=(c*r^2)^3 by ring] at v
  exact ((e.pow 3).trans v).symm.dvd

theorem relation (h : r*W=F P D p) (q : K*t=a+b*r+c*r*p+z*W) :
    F P D p*H D p r c z=U D p r K t+V P D p r a b c := by
  unfold H U V F
  unfold F at h
  linear_combination -z*D^2*p*h-D^2*p*r*q

#print axioms relation

end ThreeCubesResearch.CycloGap
