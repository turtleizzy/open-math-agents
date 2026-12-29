import Dec29CycleIdentities
import Dec28EBRamScale

/-! A small congruence lattice and an integral inverse transform. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

/-- Small congruence conditions at three for the unscaled variables. -/
structure Lattice (X Y Z : Vec ℤ) : Prop where
  r₁ : 3 ∣ X.r-Y.r
  r₂ : 3 ∣ Z.r-Y.r
  s₁ : 3 ∣ Y.s-Z.s
  s₂ : 3 ∣ X.s-Z.s
  t : 3 ∣ X.t+Y.t+Z.t

variable {X Y Z : Vec ℤ}

theorem triple (a : Eis) : (3:Eis)*a = ⟨3*a.re,3*a.im⟩ := by
  rw [show (3:Eis)=((3:ℤ):Eis) by simp]
  apply QuadraticAlgebra.ext <;> simp

theorem triple_iff (a : Eis) : (3:Eis)∣a ↔ 3∣a.re ∧ 3∣a.im := by
  constructor
  · rintro ⟨b,rfl⟩
    rw [triple]
    exact ⟨dvd_mul_right .., dvd_mul_right ..⟩
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  exact ⟨⟨p,q⟩,by rw [triple];exact QuadraticAlgebra.ext hp hq⟩

theorem Lattice.real (h : Lattice X Y Z) : ∃ U, realPart X Y Z=sc 3 U := by
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨p,hp⟩ : 3 ∣ X.r+(Y.r+Z.r) := by omega
  obtain ⟨q,hq⟩ : 3 ∣ X.s+(Y.s+Z.s) := by omega
  obtain ⟨r,hr⟩ : 3 ∣ X.t+(Y.t+Z.t) := by omega
  exact ⟨⟨p,q,r⟩,Vec.ext hp hq hr⟩

structure Regular (B : Vec Eis) : Prop where
  r : (3:Eis)∣B.r
  s : (3:Eis)∣B.s
  t : rho∣B.t

theorem lattice_iff : Lattice X Y Z ↔ Regular (mode X Y Z) := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨(triple_iff _).mpr ⟨a,b⟩,(triple_iff _).mpr ⟨c,d⟩,
      (rho_dvd _).mpr (by simp only [mode];omega)⟩
  rintro ⟨a,b,c⟩
  rw [triple_iff] at a b
  rw [rho_dvd] at c
  simp only [mode] at a b c
  exact ⟨a.1,a.2,b.1,b.2,by omega⟩

theorem inverse (A : Vec ℤ) (B : Vec Eis) (h : Regular B) :
    ∃ X Y Z, Lattice X Y Z ∧ realPart X Y Z=sc 3 A ∧ mode X Y Z=B := by
  obtain ⟨r,s,t⟩ := (show Regular B from h)
  rw [triple_iff] at r s
  rw [rho_dvd] at t
  obtain ⟨x,hx⟩ : 3 ∣ B.r.re+B.r.im := by omega
  obtain ⟨y,hy⟩ : 3 ∣ B.s.re+B.s.im := by omega
  obtain ⟨z,hz⟩ := t
  let X : Vec ℤ := ⟨A.r-x+B.r.re,A.s-y+B.s.im,A.t-z⟩
  let Y : Vec ℤ := ⟨A.r-x,A.s-y+B.s.re,A.t-z+B.t.im⟩
  let Z : Vec ℤ := ⟨A.r-x+B.r.im,A.s-y,A.t-z+B.t.re⟩
  have eq : mode X Y Z=B := by
    apply Vec.ext <;> apply QuadraticAlgebra.ext <;> simp [mode,X,Y,Z]
  refine ⟨X,Y,Z,lattice_iff.mpr (eq.symm ▸ h),?_,eq⟩
  apply Vec.ext <;> simp only [realPart,plus,X,Y,Z,sc] <;> omega

#print axioms Lattice.real
#print axioms lattice_iff
#print axioms inverse

end ThreeCubesResearch.CycleGrid
