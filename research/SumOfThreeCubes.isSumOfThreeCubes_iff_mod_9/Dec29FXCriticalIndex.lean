import Dec29SevenLattices

/-! Conditional volume saving in Dec29FXCritical.md. Fixing an additional
initial sector of the digits contributes one linear congruence and an
explicit determinant factor in the Taylor lattice. -/

namespace ThreeCubesResearch.FX.Critical
open Stride Seven

variable {L d R N M t τ a s : ℤ}

theorem lift_residue (cop : IsCoprime R M) (a : ℤ) :
    ∃ s : ℤ, R ∣ a+M*s := by
  obtain ⟨x,y,h⟩ := cop
  exact ⟨-a*y,a*x,by linear_combination -a*h⟩

theorem constrain (hd : d ≠ 0) (nl : N=d*M) (ll : L=d*R)
    (ta : τ-t=d*a) (cop : IsCoprime R M) (hs : R ∣ a+M*s)
    (m u : ℤ) :
    L ∣ (τ*m+N*u)-t*m ↔ R ∣ u-s*m := by
  rw [show (τ*m+N*u)-t*m=d*((a+M*s)*m+M*(u-s*m)) by
    rw [nl]; linear_combination m*ta,
    ll,mul_dvd_mul_iff_left hd,dvd_add_right (dvd_mul_of_dvd_left hs m)]
  exact ⟨cop.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h M⟩

def restrictBasis (R s : ℤ) (x : Vec) : Vec :=
  ![x 0,s*x 0+R*x 1,x 2]

theorem membership (hd : d ≠ 0) (nl : N=d*M) (ll : L=d*R)
    (ta : τ-t=d*a) (cop : IsCoprime R M) (hs : R ∣ a+M*s) (x : Vec) :
    L ∣ τ*x 0+N*x 1-t*x 0 ↔ ∃ y, x=restrictBasis R s y := by
  rw [constrain hd nl ll ta cop hs]
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨![x 0,l,x 2],?_⟩
    ext i
    fin_cases i <;> simp [restrictBasis]
    linarith
  · rintro ⟨y,rfl⟩
    exact ⟨y 1,by simp [restrictBasis]⟩

theorem restricted_det (N G τ g e R s : ℤ) (x y z : Vec) :
    det (primal N G τ g e (restrictBasis R s x))
        (primal N G τ g e (restrictBasis R s y))
        (primal N G τ g e (restrictBasis R s z)) =
      R*G^2*N^3*det x y z := by
  rw [primal_det]
  have h : det (restrictBasis R s x) (restrictBasis R s y)
      (restrictBasis R s z) = R*det x y z := by
    simp [restrictBasis,det,cross,dot]
    ring
  rw [h]
  ring

#print axioms lift_residue
#print axioms constrain
#print axioms membership
#print axioms restricted_det

end ThreeCubesResearch.FX.Critical
