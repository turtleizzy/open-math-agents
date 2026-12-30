import Dec30FormBasis

/-! Primitive columns and their coordinatewise squares have integral dual vectors. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 900000

theorem pair (x y : ℤ) : ∃ k l i j g : ℤ,
    k*j-l*i=1 ∧ x=g*j ∧ y= -g*i := by
  let g : ℤ := Int.gcd x y
  obtain ⟨a,ha⟩ : g ∣ x := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ : g ∣ y := Int.gcd_dvd_right x y
  by_cases hg : g=0
  · rw [hg,zero_mul] at ha hb
    exact ⟨1,0,0,1,0,by norm_num,by simp [ha],by simp [hb]⟩
  have hp : g=x*Int.gcdA x y+y*Int.gcdB x y := Int.gcd_eq_gcd_ab x y
  rw [ha,hb] at hp
  refine ⟨Int.gcdA (g*a) (g*b),Int.gcdB (g*a) (g*b),-b,a,g,?_,ha,by rw [hb]; ring⟩
  apply mul_left_cancel₀ hg
  linear_combination -hp

def basis3 (X U W : V ℤ) : M ℤ :=
  !![X 0,U 0,W 0;X 1,U 1,W 1;X 2,U 2,W 2]

theorem complete {X P : V ℤ} (hp : P ⬝ᵥ X=1) :
    ∃ U W : V ℤ, (basis3 X U W).det=1 := by
  obtain ⟨k,l,i,j,g,h,hx,hy⟩ := pair (X 0) (X 1)
  let t := P 0*j-P 1*i
  let w := P 2
  have hb : t*g+w*X 2=1 := by
    rw [vec3_dotProduct,hx,hy] at hp
    unfold t w
    linear_combination hp
  refine ⟨![-l,k,0],![-w*j,w*i,t],?_⟩
  simp [basis3,det_fin_three,hx,hy]
  linear_combination (t*g+w*X 2)*h+hb

def squares (X : V ℤ) : V ℤ := fun i => X i^2

theorem primitive_square {X P : V ℤ} (hp : P ⬝ᵥ X=1) :
    ∃ R : V ℤ, squares X ⬝ᵥ R=1 := by
  let a := P 0*X 0
  let b := P 1*X 1
  let c := P 2*X 2
  let u := a+b
  have h : u+c=1 := by simpa [u,a,b,c,vec3_dotProduct,add_assoc] using hp
  refine ⟨![P 0^2*(a+3*b)*(u+4*c),P 1^2*(3*a+b)*(u+4*c),
    P 2^2*(6*u^2+4*u*c+c^2)],?_⟩
  calc
    _ = (u+c)^4 := by rw [vec3_dotProduct];simp [squares,u,a,b,c];ring
    _ = 1 := by rw [h,one_pow]

#print axioms complete
#print axioms primitive_square

end ThreeCubesResearch.Form
