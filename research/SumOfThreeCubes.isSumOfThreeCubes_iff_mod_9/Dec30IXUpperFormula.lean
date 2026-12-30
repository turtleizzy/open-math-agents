import Mathlib

/-! Exact expansions for the combined resultant comparison. -/
namespace ThreeCubesResearch.IX.Upper

variable {ρ z y j x i h c d r H Δ : ℝ}

/-- h and c in this definition are the excesses above i and 2iW. -/
noncomputable def total (ρ z y j x i h c d r H Δ : ℝ) : ℝ :=
  let W := 2+z
  let I := i*W
  let L := (1-x)*W/2
  let B := (1+x)*W/2
  let a := (3-x)/2
  let b := (3+x)/2
  let M := 2*B-d+r
  let N := M+x+i+h
  let G := N-L+2*I
  let G' := M-B-I
  let u := W/2-y-j-i
  let v := W/2-y+j
  let s := W/2+Δ-i+y+j
  let t := W/2+Δ-i+y-j
  let f := a*(2*B-2*d+b)+b*(2*L-2*(2*I+c)+a-i-h)
  let A := W*(u+v-i-h)
  let B' := 2*W+s+t-6-I
  let F := f-b*(i+h)-s*(v-i)-t*(u-h)+M*i
  F-A-2*G-(2-2*i)*G'+ρ*(A+G+G'-W*(B'+G+G'))+
        (3+W/2-ρ*W)*Δ-(2-2*i+ρ*(W-1))*H

set_option maxHeartbeats 700000 in
theorem half_expansion :
    total (1/2) z y j x i h c d r H Δ =
      3/2-15*z/2-3*z^2+2*y^2+(2+z)*d-17*i/2-25*x/2+
      Δ*(2*i+2*y-2*z-1)+h*(Δ-i-j+y-x+z/2-7/2)+
      H*(2*i-z/2-5/2)-c*(x+3)-3*d*i+d*x-
      i^2*(2*z+6)+r*(3*i-z-5)-i*x-2*i*z-2*j^2-x^2*(z+5/2)-
      x*(z^2+15*z/2) := by
  dsimp [total]
  ring

noncomputable def reduced (ρ z y : ℝ) : ℝ :=
  1/2+2*ρ-(5+5*ρ)*z-(3/2+3*ρ)*z^2+2*y^2+(2-4*ρ)*(2+z)*y

set_option maxHeartbeats 1200000 in
theorem pay_expansion :
    total ρ z y j x i h c d r H Δ =
      reduced ρ z y+
      Δ*(2+2*i+2*y-z/2-ρ*(3*z+6))+
      h*(Δ-ρ-4*i-j+y+3*z/2-1)+c*(2*ρ*(z+1)-3*i-2)+
      r*(ρ*(z+1)-2*i+x-11/10)-
      i^2*(6*z+17)-2*j^2+
      i*(ρ*(3*z^2+11*z+9)-x*(4*z+11)-19*z/10-39/5)+
      x*(x*(z+5/2)+ρ*(2*z^2+7*z+5)-2*z-5)+
      ((1+2*ρ*(1+z)+x-3*i)*d-(2-2*i+ρ*(1+z))*H)-
      ((1+2*ρ*(1+z)+x-3*i)*((2*(2+z)+1)*x+(i+h)+(2*(i*(2+z))+c)+r)
          -(2-2*i+ρ*(1+z)-1/10)*(i*(2+z)-r)) := by
  dsimp [total,reduced]
  ring

#print axioms half_expansion
#print axioms pay_expansion

end ThreeCubesResearch.IX.Upper
