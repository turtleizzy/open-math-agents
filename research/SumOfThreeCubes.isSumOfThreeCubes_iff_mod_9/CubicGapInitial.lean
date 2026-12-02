import CubicGapReturn
import PrimeDenominatorClasses

/-! Starting pairs in a fixed residue class for the bounded-gap construction. -/
namespace ThreeCubesResearch.CubicGapInitial

open CubicGapReturn CubicGapOrbit CubicGapDirections PrimeDenominatorForms Polynomial

structure Initial (a b c d M : ℤ) where
  u : ℤ
  v : ℤ
  s : ℤ
  t : ℤ
  mid_nonzero : u≠0 ∨ v≠0
  shift_nonzero : s≠0 ∨ t≠0
  pair : PrimitivePair a b c d u v s t
  plus_unit : IsCoprime M (form a b c d (u+s) (v+t))
  minus_unit : IsCoprime M (form a b c d (u-s) (v-t))
  values_not_opposite : form a b c d (u+s) (v+t)+form a b c d (u-s) (v-t)≠0

private theorem line_primitive (r : ℤ) : IsCoprime r (1-r) := ⟨1,1,by ring⟩

private theorem nonunit_in_class {a b c d L : ℤ} (nf : Nonvanishing a b c d) (nz : L≠0) (r : ℤ) :
    ∃ k : ℤ, ¬IsUnit (form a b c d (r+L*k) (1-(r+L*k))) := by
  let A := form a b c d L (-L)
  let B := polar a b c d r (1-r) L (-L)
  let C₀ := polar a b c d L (-L) r (1-r)
  let D := form a b c d r (1-r)
  let P : ℤ[X] := C A*X^3+C B*X^2+C C₀*X+C D
  have hn : A≠0 := nf _ _ (Or.inl nz)
  have degree : P.natDegree=3 := by dsimp only [P]; compute_degree!
  have ev (k : ℤ) : P.eval k=form a b c d (r+L*k) (1-(r+L*k)) := by
    have he := substitution a b c d L (-L) r (1-r) k 1
    have x : k*L+1*r=r+L*k := by ring
    have y : k*(-L)+1*(1-r)=1-(r+L*k) := by ring
    rw [x,y] at he
    rw [he]
    simp [P,A,B,C₀,D,form]
  by_contra! all
  have sq : P^2=1 := Polynomial.funext (fun k => by
    rw [eval_pow,eval_one,ev]
    rcases Int.isUnit_iff.mp (all k) with h|h <;> norm_num [h])
  have gap := congrArg natDegree sq
  rw [natDegree_pow,degree,natDegree_one] at gap
  omega

/-- Two primitive points of the same parity can be chosen whose values are
coprime to each other and to any prescribed modulus. -/
theorem initial {a b c d : ℤ} (hc : IsCoprime a d) (nf : Nonvanishing a b c d)
    {M : ℕ} (hm : 0<M) :
    Nonempty (Initial a b c d (M:ℤ)) := by
  let L := 2*M
  have lpos : 0<L := by dsimp [L]; positivity
  obtain ⟨r₀,basecp⟩ := PrimeDenominatorClasses.primitive_unit_value (b:=b) (c:=c) hc L lpos.ne'
  obtain ⟨k,rnu⟩ := nonunit_in_class nf (by exact_mod_cast lpos.ne' : (L:ℤ)≠0) r₀
  let r := r₀+(L:ℤ)*k
  have rmod : r ≡ r₀ [ZMOD (L:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-k,by dsimp [r]; ring⟩
  have rcp := CubicValueCRT.transfer_coprime basecp (form_congr a b c d rmod ((Int.ModEq.refl 1).sub rmod)).dvd
  let f := fun x : ℤ => form a b c d x (1-x)
  have rn : f r≠0 := nf _ _ (by omega)
  obtain ⟨z,zc⟩ := PrimeDenominatorClasses.primitive_unit_value (b:=b) (c:=c) hc (f r).natAbs (Int.natAbs_ne_zero.mpr rn)
  have zcp : IsCoprime (f r) (f z) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def] at zc ⊢
    simpa only [Int.natAbs_natCast,f] using zc
  have rcl : IsCoprime (2*(M:ℤ)) (f r) := by simpa [L,f] using rcp
  obtain ⟨i,j,bij⟩ := rcl
  let h := i*(M:ℤ)*(z-r)
  let q := r+2*h
  have modr : q ≡ r [ZMOD (2*(M:ℤ))] := Int.modEq_iff_dvd.mpr ⟨-i*(z-r),by dsimp [q,h]; ring⟩
  have modz : q ≡ z [ZMOD f r] := Int.modEq_iff_dvd.mpr ⟨j*(z-r),by dsimp [q,h]; linear_combination -(z-r)*bij⟩
  have fcon (x y m : ℤ) (hxy : x ≡ y [ZMOD m]) : f x ≡ f y [ZMOD m] :=
    form_congr a b c d hxy ((Int.ModEq.refl 1).sub hxy)
  have cp : IsCoprime (f r) (f q) := CubicValueCRT.transfer_coprime zcp (fcon q z _ modz).dvd
  have rM : IsCoprime (M:ℤ) (f r) := (show IsCoprime (2*(M:ℤ)) (f r) from ⟨i,j,bij⟩).of_mul_left_right
  have qM : IsCoprime (M:ℤ) (f q) := CubicValueCRT.transfer_coprime rM
    ((fcon q r _ modr).of_dvd (dvd_mul_left (M:ℤ) 2)).dvd
  have diff : q≠r := by
    intro hqr
    rw [hqr] at cp
    exact rnu (cp.isUnit_of_dvd (dvd_refl _))
  have opp : f r+f q≠0 := by
    intro hz
    have hh : f q= -(f r) := by linarith
    exact rnu (cp.isUnit_of_dvd (hh ▸ dvd_neg.mpr (dvd_refl _)))
  let u := r+h
  let v := 1-r-h
  have xp : u+-h=r := by dsimp [u]; ring
  have yp : v+h=1-r := by dsimp [v]; ring
  have xm : u-(-h)=q := by dsimp [u,q]; ring
  have ym : v-h=1-q := by dsimp [v,q]; ring
  refine ⟨⟨u,v,-h,h,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp [u,v]; omega
  · dsimp [q] at diff; omega
  · unfold PrimitivePair
    rw [xp,yp,xm,ym]
    exact ⟨line_primitive _,line_primitive _,cp⟩
  · rw [xp,yp]; exact rM
  · rw [xm,ym]; exact qM
  · rw [xp,yp,xm,ym]; exact opp

private noncomputable def qpoly (a b c : ℤ) : ℤ[X] := C a*X^2+C b*X+C c

private theorem quad_eval (a b c x : ℤ) : (qpoly a b c).eval x=quadratic a b c x 1 := by
  simp [qpoly,quadratic]

private theorem qpoly_nonzero {a b c x y : ℤ} (nz : quadratic a b c x y≠0) : qpoly a b c≠0 := by
  intro hz
  have at₀ := congrArg (eval (0:ℤ)) hz
  have at₁ := congrArg (eval (1:ℤ)) hz
  have at₂ := congrArg (eval (-1:ℤ)) hz
  norm_num [qpoly] at at₀ at₁ at₂
  have ha : a=0 := by linarith
  have hb : b=0 := by linarith
  exact nz (by simp [quadratic,ha,hb,at₀])

/-- The rotated gradient gives square values of the Hessian away from any
finite list of rational lines. Each forbidden determinant is a nonzero
quadratic in the parameter of the gradient. -/
theorem square_ray {a b c d : ℤ} (nf : Nonvanishing a b c d)
    (hd : BinaryCubicValues.discriminant a b c d≠0) {k : ℕ}
    (S T : Fin k → ℤ) (nz : ∀ j, S j≠0 ∨ T j≠0) :
    ∃ i j h : ℤ, h≠0 ∧ hessian a b c d i j=h^2 ∧ ∀ q, S q*j-T q*i≠0 := by
  classical
  let H := qpoly (b^2-3*a*c) (b*c-9*a*d) (c^2-3*b*d)
  let Q := fun j : Fin k => qpoly (3*a*S j+b*T j) (2*(b*S j+c*T j)) (c*S j+3*d*T j)
  obtain ⟨s,t,pos,_⟩ := exists_pell_direction hd
  have hH : H≠0 := qpoly_nonzero pos.ne'
  have hQ (j : Fin k) : Q j≠0 := by
    apply qpoly_nonzero (x:=S j) (y:=T j)
    have he : quadratic (3*a*S j+b*T j) (2*(b*S j+c*T j)) (c*S j+3*d*T j) (S j) (T j) =
        3*form a b c d (S j) (T j) := by dsimp [quadratic,form]; ring
    exact he ▸ mul_ne_zero (by decide) (nf _ _ (nz j))
  let Z := H*∏ j, Q j
  have hZ : Z≠0 := mul_ne_zero hH (Finset.prod_ne_zero_iff.mpr (fun j _ => hQ j))
  have ex : ∃ x : ℤ, Z.eval x≠0 := by
    by_contra! all
    exact hZ (Polynomial.funext (fun x => by simpa using all x))
  obtain ⟨x,hx⟩ := ex
  have ev : H.eval x≠0 ∧ ∀ j, (Q j).eval x≠0 := by
    simpa [Z,Polynomial.eval_prod,Finset.prod_ne_zero_iff] using hx
  let i := b*x^2+2*c*x+3*d
  let j := -(3*a*x^2+2*b*x+c)
  have eH : H.eval x=hessian a b c d x 1 := quad_eval ..
  refine ⟨i,j,hessian a b c d x 1,eH ▸ ev.1,?_,?_⟩
  · simpa [i,j] using rotated_gradient a b c d x 1
  · intro q hh
    apply ev.2 q
    rw [show (Q q).eval x=quadratic (3*a*S q+b*T q) (2*(b*S q+c*T q)) (c*S q+3*d*T q) x 1 from quad_eval ..]
    dsimp [quadratic,i,j] at hh ⊢
    linear_combination -hh

#print axioms initial
#print axioms square_ray
end ThreeCubesResearch.CubicGapInitial
