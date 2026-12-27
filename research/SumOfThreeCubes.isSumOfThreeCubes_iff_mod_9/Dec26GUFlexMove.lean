import Dec26GUFlexEnter

/-! Norm preservation and product formula for any two opposite Pell
moves. -/
namespace ThreeCubesResearch.GUFlex.Moving

def Ux (a X W u v : ℤ) := u*X-v*(f a*X+2*c a*W)
def Uw (a X W u v : ℤ) := u*W+v*(2*e a*X+f a*W)
def S (a X W : ℤ) := -B a*X-b a*W
def slope (a X W : ℤ) :=
  -4*a*(f a*X+2*c a*W)-(a^2+3)*(2*e a*X+f a*W)

variable {a A M x y z s X W u v : ℤ}

theorem move (p : Start a A M x y z s X W)
    (du : period a A M∣u-1) (dv : period a A M∣v) :
    ∃ t : ℤ, Start a A M x y z t (Ux a X W u v) (Uw a X W u v) := by
  obtain ⟨i,hi⟩ := du
  obtain ⟨j,hj⟩ := dv
  apply p.move
  · exact ⟨i*X-j*(f a*X+2*c a*W),by unfold Ux;linear_combination X*hi-(f a*X+2*c a*W)*hj⟩
  · exact ⟨i*W+j*(2*e a*X+f a*W),by unfold Uw;linear_combination W*hi+(2*e a*X+f a*W)*hj⟩

theorem preserve (hu : u^2-D a*v^2=1) (X W : ℤ) :
    V a (Ux a X W u v) (Uw a X W u v)=V a X W := by
  unfold D at hu
  unfold V Ux Uw
  linear_combination (e a*X^2+f a*X*W+c a*W^2)*hu

theorem product (hu : u^2-D a*v^2=1) (X W p r : ℤ) :
    (p*Ux a X W u v+r*Uw a X W u v)*(p*Ux a X W u (-v)+r*Uw a X W u (-v))=
      (p*X+r*W)^2-4*v^2*V a r (-p)*V a X W := by
  unfold D at hu
  unfold V Ux Uw
  linear_combination (p*X+r*W)^2*hu

theorem first_product (hu : u^2-D a*v^2=1) (X W : ℤ) :
    S a (Ux a X W u v) (Uw a X W u v)*S a (Ux a X W u (-v)) (Uw a X W u (-v))=
      (S a X W)^2-4*v^2*V a (b a) (-B a)*V a X W := by
  unfold S
  linear_combination product hu X W (B a) (b a)

theorem second_product (hu : u^2-D a*v^2=1) (X W : ℤ) :
    K a (Ux a X W u v) (Uw a X W u v)*K a (Ux a X W u (-v)) (Uw a X W u (-v))=
      (K a X W)^2-4*v^2*V a (a^2+3) (4*a)*V a X W := by
  unfold K
  have hv := product hu X W (-(4*a)) (a^2+3)
  rw [neg_neg] at hv
  linear_combination hv

theorem first_sum (a X W u v : ℤ) :
    S a (Ux a X W u v) (Uw a X W u v)+S a (Ux a X W u (-v)) (Uw a X W u (-v))=
      2*u*S a X W := by unfold S Ux Uw;ring

theorem second_diff (a X W u v : ℤ) :
    K a (Ux a X W u v) (Uw a X W u v)-K a (Ux a X W u (-v)) (Uw a X W u (-v))=
      2*v*slope a X W := by unfold K Ux Uw slope;ring

#print axioms move
#print axioms preserve
#print axioms product

end ThreeCubesResearch.GUFlex.Moving
