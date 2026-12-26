import Dec26LiftRow

/-! Infinitesimal multiplication by an element with zero relative
trace preserves the quadratic equations to second order. -/
namespace ThreeCubesResearch.NormLift

def speed (n u v a b c d r s : ℤ) : ℤ :=
  r*(2*form a b-bil u v c d)+s*(bil u v a b-2*n*form c d)

theorem first_order (n u v a b c d r s : ℤ) :
    ∃ U V A B C D : ℤ,
      bil u v A B + bil U V a b + n*bil c d C D=0 ∧
      bil u v C D + bil U V c d + bil a b A B=0 ∧
      a*D+A*d-b*C-B*c=speed n u v a b c d r s := by
  refine ⟨n*(r*(c-2*d)+s*(a-2*b)),n*(r*(2*c-d)+s*(2*a-b)),
    r*(u-2*v)+n*s*(c-2*d),r*(2*u-v)+n*s*(2*c-d),
    r*(a-2*b)+s*(u-2*v),r*(2*a-b)+s*(2*u-v),?_,?_,?_⟩
  · unfold bil
    ring
  · unfold bil
    ring
  · unfold speed bil form
    ring

theorem transverse (n u v a b c d : ℤ) :
    ∃ r s e i j : ℤ, speed n u v a b c d r s =
      4 + (a*d-b*c)*e + i*(1-row n u v a b c d) + j*(0-tail u v a b c d) := by
  refine ⟨-3*n*bil a b c d,4-6*n*form c d,-27*n*(u*d-v*c),
    -(12*n*form c d+4),6*n*bil a b c d,?_⟩
  unfold row tail speed bil form
  ring

variable {n u v a b c d : ℤ}

theorem perturb {T : ℤ}
    (h : row n u v a b c d ≡ 1 [ZMOD (4*T)^2])
    (h' : tail u v a b c d ≡ 0 [ZMOD (4*T)^2]) (t : ℤ) :
    ∃ U V A B C D H : ℤ,
      a*d-b*c+16*T*t+4*T*(a*d-b*c)*H ≡ A*D-B*C [ZMOD (4*T)^2] ∧
      row n U V A B C D ≡ 1 [ZMOD (4*T)^2] ∧
      tail U V A B C D ≡ 0 [ZMOD (4*T)^2] ∧
      u ≡ U [ZMOD T] ∧ v ≡ V [ZMOD T] ∧ a ≡ A [ZMOD T] ∧ b ≡ B [ZMOD T] ∧
      c ≡ C [ZMOD T] ∧ d ≡ D [ZMOD T] := by
  obtain ⟨r,s,e,i,j,hs⟩ := transverse n u v a b c d
  obtain ⟨U,V,A,B,C,D,h1,h2,h3⟩ := first_order n u v a b c d r s
  let l := 4*T*t
  have he (x y : ℤ) : x ≡ x+l*y [ZMOD T] :=
    Int.modEq_iff_dvd.mpr ⟨4*t*y,by dsimp [l]; ring⟩
  refine ⟨u+l*U,v+l*V,a+l*A,b+l*B,c+l*C,d+l*D,e*t,?_,?_,?_,he _ _,he _ _,
    he _ _,he _ _,he _ _,he _ _⟩
  · obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp h
    obtain ⟨y,hy⟩ := Int.modEq_iff_dvd.mp h'
    apply Int.modEq_iff_dvd.mpr
    refine ⟨t^2*(A*D-B*C)+l*(i*x+j*y),?_⟩
    have hd : a*D+A*d-b*C-B*c =
        4+(a*d-b*c)*e+(4*T)^2*(i*x+j*y) := by
      linear_combination h3+hs+i*hx+j*hy
    dsimp [l]
    linear_combination 4*T*t*hd
  · refine Int.ModEq.trans ?_ h
    refine Int.modEq_iff_dvd.mpr ⟨-t^2*row n U V A B C D,?_⟩
    unfold row bil form
    unfold bil at h1
    dsimp [l]
    linear_combination -4*T*t*h1
  · refine Int.ModEq.trans ?_ h'
    refine Int.modEq_iff_dvd.mpr ⟨-t^2*tail U V A B C D,?_⟩
    unfold tail bil form
    unfold bil at h2
    dsimp [l]
    linear_combination -4*T*t*h2

#print axioms perturb

end ThreeCubesResearch.NormLift
