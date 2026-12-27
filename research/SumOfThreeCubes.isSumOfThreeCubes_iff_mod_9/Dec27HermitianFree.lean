import Dec27HermitianCriterion
import Dec26GUCovariant

/-! It suffices for S to divide the level difference after multiplication
by a squarefree integer prime to three. -/
namespace ThreeCubesResearch.NormGrid.Hermitian
open EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n d z S e k c r : ℤ} {q : Eis} {D : Vec Eis}

theorem relax (he : e≠0) (hs : S≠0) (hc : Squarefree (3*c)) (hk : S ∣ c*k)
    (hr : 3*r^2=e^2*S^3*(4*k-S^3)) : 2*e*S^2 ∣ e*S^3+r := by
  obtain ⟨L,hL⟩ := hk
  let u := e*S^2
  have nu : u≠0 := mul_ne_zero he (pow_ne_zero 2 hs)
  have mul_eq : 3*c*r^2=(4*L-c*S^2)*u^2 := by
    apply mul_left_cancel₀ hs
    dsimp [u]
    linear_combination c*S*hr+4*e^2*S^4*hL
  have nu' : (u:ℚ)≠0 := by exact_mod_cast nu
  have heq : ((3*c:ℤ):ℚ)*((r:ℚ)/u)^2=((4*L-c*S^2:ℤ):ℚ) := by
    rw [div_pow,←mul_div_assoc,div_eq_iff (pow_ne_zero 2 nu')]
    exact_mod_cast mul_eq
  obtain ⟨h,eh⟩ := GUCovariant.squarefree_root hc heq
  rw [eh] at heq
  have eq : 3*c*h^2=4*L-c*S^2 := by exact_mod_cast heq
  have er : r=h*u := by exact_mod_cast (div_eq_iff nu').mp eh
  have par : 2 ∣ S^2+3*h^2 := by
    apply hc.dvd_of_squarefree_of_mul_dvd_mul_left
    exact ⟨3*L,by linear_combination 3*eq⟩
  obtain ⟨p,hp⟩ := Int.two_dvd_mul_add_one S
  obtain ⟨v,hv⟩ := Int.two_dvd_mul_add_one h
  have pp : 2 ∣ S^2+S := ⟨p,by linear_combination hp⟩
  have vv : 2 ∣ h^2+h := ⟨v,by linear_combination hv⟩
  obtain ⟨x,hx⟩ := (show 2 ∣ S+h by omega)
  refine ⟨x,?_⟩
  rw [er]
  dsimp [u]
  linear_combination e*S^2*hx

theorem identity {V : Eis} (hn : V.norm=e^2*k^2)
    (h : 2*V.im-V.re=e*(S^3-2*k)) : 3*V.re^2=e^2*S^3*(4*k-S^3) := by
  rw [norm_formula] at hn
  linear_combination 4*hn - (2*V.im-V.re+e*(S^3-2*k))*h

def Cubic (n d z S : ℤ) (q : Eis) (D : Vec Eis) : Prop :=
  2*(phase n q D).im-(phase n q D).re=q.norm^4*(S^3-2*(n*d^3-z^3))

theorem row_of_div (hq : q ≠ 0) (hs : S ≠ 0)
    (h : R n D=sc (q.norm^2) ⟨z^2,d*z,d^2⟩)
    (hc : Cubic n d z S q D) (sq : Squarefree (3*c)) (dv : S ∣ c*(n*d^3-z^3)) :
    Row n d z S q D := by
  exact ⟨hq,h,hs,hc,relax (pow_ne_zero 4 (EisensteinResidual.norm_pos hq).ne')
    hs sq dv (identity (phase_norm h) hc)⟩

theorem row_of_squarefree (hq : q ≠ 0) (sq : Squarefree (3*S))
    (h : R n D=sc (q.norm^2) ⟨z^2,d*z,d^2⟩) (hc : Cubic n d z S q D) :
    Row n d z S q D :=
  row_of_div hq (right_ne_zero_of_mul sq.ne_zero) h hc sq (dvd_mul_right _ _)

theorem row_iff :
    Row n d z S q D ↔ q ≠ 0 ∧ S ≠ 0 ∧
    R n D=sc (q.norm^2) ⟨z^2,d*z,d^2⟩ ∧ Cubic n d z S q D ∧
    ∃ c : ℤ, Squarefree (3*c) ∧ S ∣ c*(n*d^3-z^3) := by
  constructor
  · intro g
    obtain ⟨x,y,h,e⟩ := g.sound
    refine ⟨g.nz,g.test.nz,g.quad,g.test.cubic,1,by simpa using Int.prime_three.squarefree,
      x^2-x*y+y^2,?_⟩
    rw [←h]
    linear_combination -e
  rintro ⟨hq,hs,h,hc,c,sq,dv⟩
  exact row_of_div hq hs h hc sq dv

#print axioms row_iff
#print axioms row_of_squarefree
end ThreeCubesResearch.NormGrid.Hermitian
