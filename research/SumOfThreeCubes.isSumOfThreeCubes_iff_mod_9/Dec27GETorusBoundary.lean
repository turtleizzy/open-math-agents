import Dec27GETorus

/-! The bound for a single primitive Eisenstein factor can be met with equality
at every admissible noncube. -/
namespace ThreeCubesResearch.Dec27GE.Torus
open EisensteinResidual NormGrid ThreeFactors

def energy (x y : ℤ) := x^2-x*y+y^2

def boundary (n : ℤ) : Prop :=
  ∃ x y z : ℤ, IsCoprime x y ∧ x^3+y^3+z^3-n=3*(y+z)*energy x y

theorem singular (u p z : ℤ) :
    (u+p)^3+(p-z)^3+z^3-3*p*energy (u+p) (p-z)=u^3-p^3-3*u*p*z := by
  unfold energy
  ring

theorem boundary_neg {n : ℤ} (h : boundary n) : boundary (-n) := by
  obtain ⟨x,y,z,⟨a,b,e⟩,g⟩ := h
  exact ⟨-x,-y,-z,⟨-a,-b,by linear_combination e⟩,by
    unfold energy at g ⊢
    linear_combination -g⟩

theorem boundary_six (t : ℤ) : boundary (6*t) := by
  exact ⟨2,1+2*t,-2*t,⟨-t,1,by ring⟩,by unfold energy; ring⟩

theorem boundary_three (t : ℤ) : boundary (6*t+3) := by
  exact ⟨1,-t,t+2,⟨1,0,by ring⟩,by unfold energy; ring⟩

theorem boundary_neg_one (t : ℤ) : boundary (9*t-1) := by
  exact ⟨3*t-1,3*t-1-3*t^2,1+3*t^2,
    ⟨2-3*t,-3,by ring⟩, by unfold energy; ring⟩

theorem boundary_two (t : ℤ) : boundary (2-9*t) := by
  let y := 27*t^2+3*t-1
  exact ⟨9*t,y,9*t-1-y,⟨t*(9*t+1)^2,y-6*t*(9*t+1),by unfold y; ring⟩,by
    unfold energy y
    ring⟩

theorem boundary_all (n : ℤ) (a : n%9 ≠ 4) (b : n%9 ≠ 5) : boundary n := by
  have h : n=6*(n/6) ∨ n=6*(n/6)+3 ∨ n=9*((n+1)/9)-1 ∨
      n= -(9*((1-n)/9)-1) ∨ n=2-9*((2-n)/9) ∨ n= -(2-9*((2+n)/9)) := by omega
  rcases h with h | h | h | h | h | h <;> rw [h]
  · exact boundary_six _
  · exact boundary_three _
  · exact boundary_neg_one _
  · exact boundary_neg (boundary_neg_one _)
  · exact boundary_two _
  · exact boundary_neg (boundary_two _)

variable {n x y p H k : ℤ} {W V : Vec ℤ}

structure Row (n x y p H k : ℤ) (W V : Vec ℤ) : Prop where
  nonzero : p ≠ 0
  coefficient : Allowed n k
  bound : Small n p W
  value : n=x^3+p*H
  left : N n W=k*p
  right : mul n V W=sc k (thetaSub x)
  factor : (k:Eis)^2 * ((3:Eis)*sheet y x) ∣ N (n:Eis) (twist n W V)

theorem Row.divides (h : Row n x y p H k W V) (a b : ℤ) :
    3*energy x y ∣ (a*x+b*y)*gap p H y := by
  have hk := h.coefficient.1
  have f := h.factor
  rw [cubic_norm h.nonzero (by omega : k≠0) h.value h.left h.right] at f
  obtain ⟨D,hd⟩ := f
  have dv : charge p x H=3*sheet y x*D := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show (k:Eis) ≠ 0 by
      exact_mod_cast (by omega : k≠0)))
    rw [hd,mul_assoc]
  let G := D-sheet (p-y) x
  have e : (gap p H y:Eis) = 3*sheet y x*G := by
    rw [split] at dv
    unfold G
    linear_combination dv
  have hr := congrArg QuadraticAlgebra.re e
  have hi := congrArg QuadraticAlgebra.im e
  simp only [sheet,pair,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat,Int.cast_id] at hr hi
  refine ⟨a*G.im+b*G.re,?_⟩
  unfold energy
  linear_combination (a*x+b*y)*hr+(a*y-(a+b)*x)*hi

theorem Row.solve (h : Row n x y p H k W V) {a b : ℤ}
    (ne : a*x+b*y≠0) (small : |(a*x+b*y)*gap p H y| < 3*energy x y) :
    x^3+y^3+(p-y)^3=n := by
  have eq := Int.eq_zero_of_abs_lt_dvd (h.divides a b) small
  have e := (mul_eq_zero.mp eq).resolve_left ne
  unfold gap at e
  linear_combination p*e-h.value

theorem make (hn : ReciprocalPlane.Noncube n) {z j : ℤ}
    (e : x^3+y^3+z^3-n=3*(y+z)*(energy x y*j)) :
    ∃ H k W V, Row n x y (y+z) H k W V ∧ gap (y+z) H y=3*(energy x y*j) := by
  let H := y^2-y*z+z^2-3*(energy x y*j)
  have v : n=x^3+(y+z)*H := by unfold H; linear_combination -e
  have hp : y+z ≠ 0 := by
    intro he
    apply hn x
    rw [v,he,zero_mul,add_zero]
  obtain ⟨k,W,V,hk,b,nw,vw⟩ := supply hn hp (x:=x) ⟨H,by linear_combination v⟩
  have g : gap (y+z) H y=3*(energy x y*j) := by unfold gap H; ring
  refine ⟨H,k,W,V,⟨hp,hk,b,v,nw,vw,?_⟩,g⟩
  have h1 := hk.1
  rw [cubic_norm hp (by omega : k≠0) v nw vw,split _ _ _ y,g]
  push_cast
  have enr : (energy x y:Eis)=sheet y x * star (sheet y x) := by
    rw [←norm_eis,norm_formula]
    simp only [sheet,pair,energy]
    push_cast
    ring
  rw [enr,add_sub_cancel_left]
  exact ⟨sheet z x+star (sheet y x)*(j:Eis),by ring⟩

theorem boundary_row (hn : ReciprocalPlane.Noncube n)
    (a : n%9 ≠ 4) (b : n%9 ≠ 5) :
    ∃ x y p H k W V, Row n x y p H k W V ∧ IsCoprime x y ∧
      gap p H y=3*energy x y := by
  obtain ⟨x,y,z,cop,e⟩ := boundary_all n a b
  obtain ⟨H,k,W,V,h,g⟩ := make hn (j:=1) (x:=x) (y:=y) (z:=z) (by simpa using e)
  exact ⟨x,y,y+z,H,k,W,V,h,cop,by simpa using g⟩

theorem exact_iff (hn : ReciprocalPlane.Noncube n) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
    ∃ x y p H k W V a b, Row n x y p H k W V ∧ a*x+b*y≠0 ∧
      |(a*x+b*y)*gap p H y| < 3*energy x y := by
  constructor
  · rintro ⟨x,y,z,e⟩
    obtain ⟨H,k,W,V,h,g⟩ := make hn (j:=0) (x:=x) (y:=y) (z:=z) (by simp [e])
    have nz : 0 < x^2+y^2 := by
      by_cases hx : x=0
      · have hy : y ≠ 0 := by
          intro hy
          apply hn z
          simpa [hx,hy] using e.symm
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    refine ⟨x,y,y+z,H,k,W,V,x,y,h,by nlinarith,?_⟩
    simp only [g,mul_zero,abs_zero]
    unfold energy
    nlinarith [sq_nonneg (x-y)]
  · rintro ⟨x,y,p,H,k,W,V,a,b,h,ne,small⟩
    exact ⟨x,y,p-y,h.solve ne small⟩

#print axioms boundary_all
#print axioms boundary_row
#print axioms exact_iff
end ThreeCubesResearch.Dec27GE.Torus
