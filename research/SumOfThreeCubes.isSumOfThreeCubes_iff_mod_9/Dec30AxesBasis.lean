import Dec30AxesDen

/-! A short determinant-B basis exists inside the original plane at each good site. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X : ℕ} {a c x y : ℤ}

theorem half_depth (b : ℕ) (X : ℕ) : X^(depth b)=X^(2*m b)*X^(2*m b) := by
  rw [←pow_add]
  congr 1
  unfold depth
  omega

theorem Excellent.gap (e : Excellent A T E b X) (g : Plane A T E b X x y)
    (r : x≠0 ∨ y≠0) : (X:ℤ)^(short b)< max |x| |y| := by
  by_contra! h
  exact e x y ⟨r,g,(max_le_iff.mp h).1,(max_le_iff.mp h).2⟩

theorem basis (pb : 0< b) (xp : 0< X) (e : Excellent A T E b X) :
    ∃ a c : ℤ, IsCoprime a c ∧
      (∀ x y : ℤ, Kernel a c (↑(X^(depth b):ℕ):ℤ) x y → Plane A T E b X x y) ∧
      Nonempty (SmallBasis a c (↑(X^(depth b):ℕ):ℤ) (2*(X:ℤ)^(side b))) := by
  let W := atPower T E b X
  obtain ⟨d,a,c,k,h,r⟩ := normalize_pair (slope A W 1) (slope A W 2)
  have g (x y : ℤ) (v : Kernel a c (↑(X^(depth b):ℕ):ℤ) x y) : Plane A T E b X x y := by
    change (↑(X^(depth b):ℕ):ℤ)∣x*slope A W 2-y*slope A W 1
    rw [h,r,show x*(d*c)-y*(d*a)=d*(x*c-y*a) by ring]
    exact dvd_mul_of_dvd_right v d
  refine ⟨a,c,k,g,?_⟩
  obtain ⟨x,y,n,l1,l2,lat⟩ := pigeon _ (show 0< X^(2*m b) by positivity) a c
  rw [←half_depth] at lat
  rw [Nat.cast_pow] at l1 l2
  obtain ⟨F⟩ := complete k lat n l1 l2
  have bp : 0<(↑(X^(depth b):ℕ):ℤ) := by positivity
  have nz : F.x≠0 ∨ F.y≠0 := by
    by_contra! p
    have := F.area
    rw [p.1,p.2,zero_mul,zero_mul,sub_self] at this
    exact bp.ne this
  have hh := e.gap (g _ _ F.first) nz
  apply F.reduce bp (by positivity) hh.le
  · rw [half_depth,Nat.cast_mul,Nat.cast_pow]
  · exact pow_le_pow_right₀ (by omega) (Nat.le_succ _)
  · have := scales pb
    rw [←pow_add,←pow_add,show short b+side b=2*m b+2*m b by unfold short side;omega]

#print axioms basis

end ThreeCubesResearch.Axes
