import Dec27QuadRegular

/-! Projection along w=u+v y works for the diagonal case as well.
This supplies a point on every large-prime fiber required for fixed frames. -/
namespace ThreeCubesResearch.CubicStep.Quad
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a c n k : ZMod p}

theorem diagonal (hp : 500<p) (ha : a≠0) (hc : c≠0) : Ordinary a 0 c := by
  obtain ⟨v,nv,ev⟩ : ∃ v : ZMod p, v≠0 ∧ v^3-a≠0 := by
    by_cases h : a=1
    · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
      rw [h,show (-1:ZMod p)^3-1= -2 by ring]
      exact neg_ne_zero.mpr (small hp).1
    exact ⟨1,one_ne_zero,by rw [one_pow];exact sub_ne_zero.mpr (Ne.symm h)⟩
  let B := -2*a*c*(a+v^3)
  let D := c^2*(a-v^3)^2
  have he : B^2-4*a^2*D≠0 := by
    rw [show B^2-4*a^2*D=2^4*a^3*c^2*v^3 by unfold B D;ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (small hp).1)
      (pow_ne_zero _ ha)) (pow_ne_zero _ hc)) (pow_ne_zero _ nv)
  obtain ⟨u,hu,ns⟩ := select hp he (Or.inl (pow_ne_zero _ ha))
    (exceptions a 0 c fun w y => w-v*y) (few _ _ _ _)
  let P : Cubic (ZMod p) := ⟨v^3-a,3*v^2*u,3*v*u^2,u^3-c⟩
  have h : ¬IsSquare P.discr := by
    rw [show P.discr= -27*(a^2*u^6+B*u^3+D) by unfold Cubic.discr P B D;dsimp;ring]
    exact ns
  obtain ⟨y,ey,dy⟩ := simple P ev h
  dsimp [P] at ey dy
  let w := u+v*y
  have f : w^3-a*y^3-3*0*w*y-c=0 := by unfold w;linear_combination ey
  refine ⟨w,y,f,away hu (show w-v*y=u by unfold w;ring) f,?_⟩
  by_contra! bad
  apply dy
  unfold w at bad
  linear_combination v*bad.1+bad.2

theorem ordinary (hp : 500<p) (hn : n≠0) (hs : k=0 → ∃ z, z^3=n) :
    Ordinary (n+3*k) (n+2*k) (n^2+3*n*k+3*k^2) := by
  by_cases hk : k=0
  · obtain ⟨z,hz⟩ := hs hk
    have nz : z≠0 := by intro e;apply hn;rw [←hz,e];ring
    refine ⟨z^2,0,by rw [hk,←hz];ring,by simpa using pow_ne_zero 2 nz,Or.inl ?_⟩
    simpa only [mul_zero,sub_zero] using mul_ne_zero (small hp).2 (pow_ne_zero 2 (pow_ne_zero 2 nz))
  have hd : (n+3*k)*(n^2+3*n*k+3*k^2)-(n+2*k)^3≠0 := by
    rw [show (n+3*k)*(n^2+3*n*k+3*k^2)-(n+2*k)^3=k^3 by ring]
    exact pow_ne_zero _ hk
  by_cases hb : n+2*k=0
  · rw [hb,zero_pow (by decide : 3≠0),sub_zero] at hd
    rw [hb]
    exact diagonal hp (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd)
  apply regular hp hb hd
  by_cases h : n+3*k=0
  · right
    rw [show n^2+3*n*k+3*k^2=3*k^2 by linear_combination n*h]
    exact mul_ne_zero (small hp).2 (pow_ne_zero _ hk)
  exact Or.inl h

#print axioms ordinary
end
end ThreeCubesResearch.CubicStep.Quad
