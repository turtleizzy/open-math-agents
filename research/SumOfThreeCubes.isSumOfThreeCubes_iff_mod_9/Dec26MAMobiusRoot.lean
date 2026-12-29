import Dec26MAMobiusCore

/-! Polynomial representatives of prescribed cube classes. The auxiliary
identity multiplies the proposed representative by an invertible factor. -/
namespace ThreeCubesResearch.Mobius

variable {S G t n L U V W Q : ℤ}

def coeff (S G t U V W Q : ℤ) :=
  -U*sigma S+56*W*S^3-784*W*Q^3*t+V*S^5-56*V*G*S^2
def poly (S G t U V W Q : ℤ) :=
  l S G*coeff S G t U V W Q+81*(1+9*Q^2*(U-V)*t)*Q^4*t*S^2
def root (n L S G t U V W Q : ℤ) := n*L^2*poly S G t U V W Q

theorem invert (hs : S=1+9*Q^2*U*t) (hg : G=Q^3*t)
    (hr : 81*U^3=784*Q^2*V) (hw : Q=9*W) :
    9*Q^2*S*t*poly S G t U V W Q=l S G-(1+9*Q^2*(U-V)*t)*j S G := by
  have hp : (9*Q^2*U)^3=784*(Q^3)^2*(9*Q^2*V) := by
    linear_combination 9*Q^6*hr
  have he := inverse hs hg hp
  unfold part at he
  unfold poly coeff
  rw [hw] at he ⊢
  linear_combination he

theorem congruence (hs : S=1+9*Q^2*U*t) (hg : G=Q^3*t)
    (hr : 81*U^3=784*Q^2*V) (hw : Q=9*W) :
    j S G∣9*S*G*root n L S G t U V W Q-n*Q*L^2*l S G := by
  refine ⟨-n*Q*L^2*(1+9*Q^2*(U-V)*t),?_⟩
  unfold root
  linear_combination n*Q*L^2*invert hs hg hr hw + 9*S*n*L^2*poly S G t U V W Q*hg

theorem cube_dvd {z : ℤ} (hg : G=Q^3*t) (ht : t=n^2*L^6)
    (hc : j S G∣9*S*G*z-n*Q*L^2*l S G) (hi : IsCoprime (j S G) (9*S*G)) :
    j S G∣z^3-n := by
  apply (show IsCoprime (j S G) ((9*S*G)^3) from hi.pow_right).dvd_of_dvd_mul_left
  have hn : (n*Q*L^2)^3=n*G := by rw [hg,ht];ring
  let A := 9*S*G*z
  let B := n*Q*L^2*l S G
  have hb : B^3=n*G*l S G^3 := by unfold B;rw [mul_pow,hn]
  have hd : j S G∣A^3-B^3 := by
    rw [show A^3-B^3=(A-B)*(A^2+A*B+B^2) by ring]
    exact dvd_mul_of_dvd_left hc _
  rw [hb] at hd
  have he : (9*S*G)^3*(z^3-n)=A^3-n*G*l S G^3+n*G*j S G := by
    unfold A
    linear_combination n*G*(factor S G).2
  rw [he]
  exact dvd_add hd (dvd_mul_left _ _)

#print axioms invert
#print axioms congruence
#print axioms cube_dvd
end ThreeCubesResearch.Mobius
