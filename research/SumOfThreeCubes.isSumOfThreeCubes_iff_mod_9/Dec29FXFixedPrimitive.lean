import Dec29FXFixedGap

/-! The fibre identities used in Dec29FXFixedPrimitive. -/
namespace ThreeCubesResearch.FX.FixedOne
section
variable {R : Type*} [CommRing R]

theorem fibre (z u v w k : R) {j : R} (hj : j^2+j+1=0)
    (hz : k*z = pole u v w k) :
    let p := z+u+j*(u-v)
    let r := z+u+j^2*(u-v)
    let f := u*v+j*w
    let g := u*v+j^2*w
    p+r=2*z+u+v ∧ 3*u*v=(p+r)^2-3*z*(p+r)+3*z^2-p*r ∧
    f*g = k*(p+r-3*z) ∧ f=(1-j^2)*(u*v)+j^2*g := by
  dsimp only
  have hs : z+u+j*(u-v)+(z+u+j^2*(u-v)) = 2*z+u+v := by
    linear_combination (u-v)*hj
  rw [hs]
  unfold pole q at hz
  refine ⟨rfl,?_,?_,?_⟩
  · linear_combination ((z+u)*(u-v)+(j-1)*(u-v)^2)*hj
  · linear_combination hz+(u*v*w+(j-1)*w^2)*hj
  · linear_combination -j*(j-1)*w*hj

theorem fibre_edge (z u v w k : R) {j : R} (hj : j^2+j+1=0)
    (hz : k*z = pole u v w k) :
    edgeX u v w k+j*edgeY u v w k+k^2*(2+j) =
    k*(z+u+j*(u-v))*(u*v+j*w) := by
  unfold edgeX edgeY
  rw [← hz]
  linear_combination -k*(u-v)*w*hj

theorem fibre_zero (a b k : R) :
    pole (-a) (-a) (a^2*(b+1)) k = -2*a*k-a^4*(b^2+b+1) := by
  unfold pole q
  ring
end

#print axioms fibre
#print axioms fibre_edge
#print axioms fibre_zero
end ThreeCubesResearch.FX.FixedOne
