import Dec29CycleLeading

/-! At levels divisible by three exactly once the determinant is fixed modulo nine. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

private theorem small : ∀ k b e r d : ZMod 3,
    k≠0 → d≠0 → k*b^3-k^2*e^3=0 → b*r^2+k*e^2*r-d=0 →
    b+d=0 ∧ r-e=0 ∧ e≠0 ∧ b*e*r+d=0 := by decide +kernel

theorem initial {k b e r d : ℤ} (u : ¬3∣k) (v : ¬3∣d)
    (a : 3∣k*b^3-k^2*e^3) (c : 3∣b*r^2+k*e^2*r-d) :
    3∣b+d ∧ 3∣r-e ∧ ¬3∣e ∧ 3∣b*e*r+d := by
  have cast (i : ℤ) : 3∣i ↔ (i:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd i 3).symm
  simp only [cast,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow] at u v a c ⊢
  exact small _ _ _ _ _ u v a c

structure Shape (X Y Z : Vec ℤ) (d : ℤ) : Prop where
  rX : 3∣X.r
  rY : 3∣Y.r
  rZ : 3∣Z.r
  sX : 3∣X.s+d
  sY : 3∣Y.s+d
  sZ : 3∣Z.s+d
  step : ¬3∣Y.t-X.t
  phase : 9∣(X.r+Y.r+Z.r)-3*(Y.t-X.t)
  volume : 9∣det X Y Z+3*d

variable {X Y Z : Vec ℤ} {n d m : ℤ}

theorem shape_of_two (j : Ramified n) (v : ¬3∣d) (l : Lattice X Y Z)
    (a : 27∣(cycle n X Y Z).r) (c : 27∣(cycle n X Y Z).s-9*d) :
    Shape X Y Z d := by
  obtain ⟨⟨k,rfl⟩,k0⟩ := j
  have ku : ¬3∣k := by omega
  obtain ⟨x,hx⟩ := l.r₁
  obtain ⟨z,hz⟩ := l.r₂
  obtain ⟨i,hi⟩ := l.s₂
  obtain ⟨j,hj⟩ := l.s₁
  obtain ⟨w,hw⟩ := l.t
  let e := Y.t-X.t
  have eX : X=⟨Y.r+3*x,Z.s+3*i,X.t⟩ := Vec.ext (by dsimp;omega) (by dsimp;omega) rfl
  have eY : Y=⟨Y.r+3*0,Z.s+3*j,X.t+e⟩ :=
    Vec.ext (by dsimp;omega) (by dsimp;omega) (by dsimp [e];omega)
  have eZ : Z=⟨Y.r+3*z,Z.s,X.t-e+3*(w-X.t)⟩ :=
    Vec.ext (by dsimp;omega) rfl (by dsimp [e];omega)
  have h := base_mod k Y.r x 0 z Z.s i j X.t e (w-X.t)
  rw [←eX,←eY,←eZ] at h
  have dY : 3∣Y.r := Int.prime_three.dvd_of_dvd_pow
    (show 3∣Y.r^3 by omega)
  obtain ⟨p,hp⟩ : 3∣X.r := by omega
  obtain ⟨q,hq⟩ := dY
  obtain ⟨r,hr⟩ : 3∣Z.r := by omega
  have fX : X=⟨3*p,Z.s+3*i,X.t⟩ := Vec.ext hp (by dsimp;omega) rfl
  have fY : Y=⟨3*q,Z.s+3*j,X.t+e⟩ :=
    Vec.ext hq (by dsimp;omega) (by dsimp [e];omega)
  have fZ : Z=⟨3*r,Z.s,X.t-e+3*(w-X.t)⟩ :=
    Vec.ext hr rfl (by dsimp [e];omega)
  have r1 := r_mod k p q r Z.s i j X.t e (w-X.t)
  have s1 := s_mod k p q r Z.s i j X.t e (w-X.t)
  have d1 := det_mod p q r Z.s i j X.t e (w-X.t)
  rw [←fX,←fY,←fZ] at r1 s1 d1
  rw [show 3*Z.s*e*(p+q+r)=3*(Z.s*e*(p+q+r)) by ring] at d1
  obtain ⟨b,g,u,t⟩ := initial (b:=Z.s) (e:=e) (r:=p+q+r) ku v (by omega) (by omega)
  exact ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩,by omega,by omega,b,u,
    by change 9∣(X.r+Y.r+Z.r)-3*e;omega,by omega⟩

theorem Tests.det_shape (j : Ramified n) (u : ¬3∣d)
    (h : Tests n d m X Y Z) (w : 27∣m) : Shape X Y Z d :=
  shape_of_two j u h.shape.toLattice (w.trans h.r) (w.trans h.s)

theorem Shape.nonzero (h : Shape X Y Z d) (u : ¬3∣d) :
    det X Y Z ≠ 0 ∧ ¬9∣det X Y Z := by
  have := h.volume
  omega

#print axioms shape_of_two
#print axioms Tests.det_shape
#print axioms Shape.nonzero

end ThreeCubesResearch.CycleGrid
