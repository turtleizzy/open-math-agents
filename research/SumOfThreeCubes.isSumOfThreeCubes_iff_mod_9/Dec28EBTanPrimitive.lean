import Dec28EBTanBoth

/-! Unrestricted integral projected tangents and the common factor at three. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n k : ℤ} {P D : Point ℤ} {A : Vec ℤ} {B : Vec Eis}

theorem move_scale (n k : ℤ) (P D : Point ℤ) :
    move n P (scale k D) = scale (k^3) (move n P D) := by
  funext i
  simp only [move,combine,scale,F,mix]
  ring

theorem deltaS_scale (k : ℤ) (P D : Point ℤ) :
    deltaS (scale k D) P=sc k (deltaS D P) := by
  rw [deltaS,deltaS,S_scale,H_scale]
  apply Vec.ext <;> simp only [delta,diff,sc] <;> ring

theorem deltaC_scale (k : ℤ) (P D : Point ℤ) :
    deltaC (scale k D) P=sc (k:Eis) (deltaC D P) := by
  rw [deltaC,deltaC,C_scale,H_scale]
  apply Vec.ext <;> simp only [delta,diff,sc,liftE,Int.cast_mul] <;> ring

theorem tangent_multiplier (h : Project n A B P) (u : S P≠0) (m : mix n P D=0)
    (r : Multiplier (P 0) (P 1) (P 2) k) :
    ∃ X Y, Project n X Y (scale (k^3) (move n P D)) := by
  obtain ⟨X,x⟩ := divideS h m r
  obtain ⟨Y,y⟩ := divideC h m r
  rw [←move_scale]
  refine ⟨X,Y,tangent_quotients h u ?_ ?_ ?_⟩
  · unfold mix at m ⊢
    simp only [scale]
    linear_combination k*m
  · rwa [deltaS_scale]
  rwa [deltaC_scale]

/-- With primitive spatial coordinates and pair sum prime to three,
every integral tangent lifts with its original homogeneous scale. -/
theorem tangent_primitive (h : Project n A B P) (u : ¬3∣S P) (m : mix n P D=0)
    (g : content3 (P 0) (P 1) (P 2)=1) :
    ∃ X Y, Project n X Y (move n P D) := by
  have e : S P≠0 := fun z => u (by rw [z];exact dvd_zero _)
  have t : scale ((1:ℤ)^3) (move n P D)=move n P D := by funext i; simp [scale]
  simpa only [t] using tangent_multiplier h e m (k:=1) (Or.inr ⟨rfl,g,u⟩)

/-- For an arbitrary lifted point, a factor of 27 times the sixth
power of the spatial content clears both tangent quotients. -/
theorem tangent_content (h : Project n A B P) (u : S P≠0) (m : mix n P D=0) :
    ∃ X Y, Project n X Y
      (scale (27*content3 (P 0) (P 1) (P 2)^6) (move n P D)) := by
  rw [show ∀ g : ℤ, 27*g^6=(3*g^2)^3 by intro g;ring]
  exact tangent_multiplier h u m (Or.inl rfl)

theorem tangent_27 (h : Project n A B P) (u : S P≠0) (m : mix n P D=0)
    (g : content3 (P 0) (P 1) (P 2)=1) :
    ∃ X Y, Project n X Y (scale 27 (move n P D)) := by
  simpa only [g,one_pow,mul_one] using tangent_content h u m

#print axioms tangent_primitive
#print axioms tangent_content
#print axioms tangent_27

end ThreeCubesResearch.FixedGrid
