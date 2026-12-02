import ResidualSplitSupport

/-! Every primitive binary residual has an Eisenstein cubic parametrization
whose fixed factor has rational integer norm dividing the cube-free coefficient.
A choice of sign normalizes both integral coefficients of this factor at 3. -/

namespace ThreeCubesResearch.ResidualNormClasses
open QuadraticAlgebra EisensteinResidual EisensteinCube InertResidualFactors

private theorem extract {A B : Eis} {m u : ℤ} (mn : m≠0)
    (cop : IsCoprime A B) (p : A*B=(m:Eis)*(u:Eis)^3) :
    ∃ d t : Eis, A=d*t^3 ∧ d∣(m:Eis) := by
  have mn' : (m:Eis)≠0 := by intro h;exact mn (by simpa using congrArg QuadraticAlgebra.re h)
  obtain ⟨d₀,e₀,dA,eB,me⟩ := exists_dvd_and_dvd_of_dvd_mul (show (m:Eis)∣A*B from ⟨(u:Eis)^3,p⟩)
  obtain ⟨a,ha⟩ := dA
  obtain ⟨b,hb⟩ := eB
  have E : a*b=(u:Eis)^3 := by
    apply mul_left_cancel₀ mn'
    rw [ha,hb,me] at p; rw [me]; linear_combination p
  have ab := (cop.of_isCoprime_of_dvd_left (show a∣A from ⟨d₀,by rw [ha];ring⟩)).of_isCoprime_of_dvd_right
    (show b∣B from ⟨e₀,by rw [hb];ring⟩)
  obtain ⟨t,c,hc⟩ := exists_associated_pow_of_mul_eq_pow' ab E
  refine ⟨d₀*(c:Eis),t,by rw [ha,←hc]; ring,?_⟩
  exact ⟨(↑(c⁻¹):Eis)*e₀,by rw [me]; simp [mul_assoc]⟩

private theorem norm_dvd {A d : Eis} {m : ℤ} (cop : IsCoprime A (star A))
    (dv : d∣A) (dm : d∣(m:Eis)) : d.norm∣m := by
  obtain ⟨t,ht⟩ := dv
  obtain ⟨v,hv⟩ := dm
  have co := (cop.of_isCoprime_of_dvd_left ⟨t,ht⟩).of_isCoprime_of_dvd_right
    (show star d∣star A from ⟨star t,by rw [ht,star_mul,mul_comm]⟩)
  have dvm : star d∣(m:Eis) := ⟨star v,by simpa [mul_comm] using congrArg star hv⟩
  obtain ⟨h,H⟩ := co.mul_dvd (show d∣(m:Eis) from ⟨v,hv⟩) dvm
  rw [←algebraMap_norm_eq_mul_star] at H
  exact ⟨h.re,by simpa [re_mul] using congrArg QuadraticAlgebra.re H⟩

theorem coordinates (d t : Eis) :
    (d*t^3).re=d.re*realCube t.re t.im-d.im*imagCube t.re t.im ∧
    (d*t^3).im=d.re*imagCube t.re t.im+d.im*realCube t.re t.im-d.im*imagCube t.re t.im := by
  constructor <;> simp [pow_succ,re_mul,im_mul,realCube,imagCube] <;> ring

private theorem orient {A d t : Eis} (eq : A=d*t^3) (h3 : A.re≡A.im [ZMOD 3])
    (au : ¬3∣A.re) : ∃ D T : Eis, A=D*T^3 ∧ D.norm=d.norm ∧ D.re%3=1 ∧ D.im%3=1 := by
  let R := realCube t.re t.im
  let S := imagCube t.re t.im
  have ha : A.re=d.re*R-d.im*S := (congrArg QuadraticAlgebra.re eq).trans (coordinates d t).1
  have hb : A.im=d.re*S+d.im*R-d.im*S := (congrArg QuadraticAlgebra.im eq).trans (coordinates d t).2
  have zero : (S:ZMod 3)=0 := by dsimp [S,imagCube];push_cast;rw [show (3:ZMod 3)=0 by decide];ring
  have hu : (A.re:ZMod 3)≠0 := fun h => au ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have ab := (ZMod.intCast_eq_intCast_iff A.re A.im 3).mpr h3
  have h1 := congrArg (fun z:ℤ=>(z:ZMod 3)) ha
  have h2 := congrArg (fun z:ℤ=>(z:ZMod 3)) hb
  push_cast at h1 h2
  simp [zero] at h1 h2
  have c : (d.re:ZMod 3)=(d.im:ZMod 3) := by
    apply mul_right_cancel₀ (show (R:ZMod 3)≠0 from fun h => hu (by simp [h1,h]))
    linear_combination -h1+ab+h2
  have nz : (d.re:ZMod 3)≠0 := fun h => hu (by simp [h1,h])
  have neq : ¬3∣d.re := fun h => nz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have cc : d.re%3=d.im%3 := (ZMod.intCast_eq_intCast_iff _ _ 3).mp c
  by_cases h : d.re%3=1
  · exact ⟨d,t,eq,rfl,h,by omega⟩
  · exact ⟨-d,-t,by rw [eq];ring,by simp [norm_formula],by simp;omega,by simp;omega⟩

theorem primitive_class {m a b u : ℤ} (nz : m≠0) (cop : IsCoprime a b)
    (au : ¬3∣a) (h3 : a≡b [ZMOD 3]) (sum3 : ¬3∣a+b) (n3 : IsCoprime 3 (Q a b))
    (eq : a^3+b^3=m*u^3) :
    ∃ d t : Eis, (⟨a,b⟩:Eis)=d*t^3 ∧ 0<d.norm ∧ d.norm∣m ∧
      IsCoprime d.re d.im ∧ d.re%3=1 ∧ d.im%3=1 := by
  let A : Eis := ⟨a,b⟩
  have AB : A*star A=((Q a b:ℤ):Eis) := by rw [←algebraMap_norm_eq_mul_star];simp [A,Q,norm_formula]
  have cs := conjugates_coprime cop n3
  have co : IsCoprime ((a+b:ℤ):Eis) (A*star A) := by rw [AB];exact (sum_coprime cop sum3).intCast
  have co' := co.symm.of_isCoprime_of_dvd_left (dvd_mul_right A (star A))
  have F : A*(((a+b:ℤ):Eis)*star A)=(m:Eis)*(u:Eis)^3 := by
    rw [show A*(((a+b:ℤ):Eis)*star A)=((a+b:ℤ):Eis)*(A*star A) by ring,AB]
    exact_mod_cast (show (a+b)*Q a b=m*u^3 by unfold Q;linear_combination eq)
  obtain ⟨d,t,E,dm⟩ := extract nz (co'.mul_right cs) F
  have nd := norm_dvd cs ⟨t^3,E⟩ dm
  obtain ⟨D,T,H,hn,hr,hi⟩ := orient E h3 au
  have DN : D≠0 := by
    intro dz; rw [dz,zero_mul] at H
    have aa : a=0 := congrArg QuadraticAlgebra.re H
    exact au (aa ▸ dvd_zero _)
  have aa := (congrArg QuadraticAlgebra.re H).trans (coordinates D T).1
  have bb := (congrArg QuadraticAlgebra.im H).trans (coordinates D T).2
  change a=_ at aa
  change b=_ at bb
  obtain ⟨i,j,I⟩ := cop
  let R := realCube T.re T.im
  let S := imagCube T.re T.im
  have PC : IsCoprime D.re D.im := by
    refine ⟨i*R+j*S,-i*S+j*(R-S),?_⟩
    dsimp [R,S];linear_combination I-i*aa-j*bb
  exact ⟨D,T,H,norm_pos DN,hn ▸ nd,PC,hr,hi⟩

theorem ramified {n x y z u : ℤ} {m : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (free : CubeFreeResidual.CubeFree m) (rep : x^3+y^3+z^3=n) (residual : z^3+(m:ℤ)*u^3=n) :
    ∃ (g v : ℤ) (d t : Eis),
      let A := d*t^3
      x=g*A.re ∧ y=g*A.im ∧ u=g*v ∧ IsCoprime A.re A.im ∧ A.re^3+A.im^3=(m:ℤ)*v^3 ∧
      0<d.norm ∧ d.norm∣(m:ℤ) ∧ IsCoprime d.re d.im ∧ d.re%3=1 ∧ d.im%3=1 := by
  obtain ⟨xx,yy,uu,mm,_⟩ := RamifiedResidualCofactors.residues hn rep residual
  have E : x^3+y^3=(m:ℤ)*u^3 := by linear_combination rep-residual
  obtain ⟨g,a,b,v,gx,gy,gu,cop,am,bm,um,eq⟩ := InertResidual114.primitive free xx yy uu E
  obtain ⟨at3,sum3,norm3⟩ := InertResidualDescent.three_units am bm um mm eq
  have nz : (m:ℤ)≠0 := fun h => mm (h ▸ dvd_zero _)
  obtain ⟨d,t,H,pos,dv,dc,j3,k3⟩ := primitive_class nz cop am at3 sum3 norm3 eq
  refine ⟨g,v,d,t,?_⟩
  dsimp only
  rw [←H]
  exact ⟨gx,gy,gu,cop,eq,pos,dv,dc,j3,k3⟩

end ThreeCubesResearch.ResidualNormClasses
