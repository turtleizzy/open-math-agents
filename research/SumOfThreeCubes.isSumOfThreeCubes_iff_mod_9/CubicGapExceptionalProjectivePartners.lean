import CubicGapExceptionalPolePartners

/-! Algebraic representatives of simultaneous old and new pole directions. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalProjectivePartners
open CubicPath CubicGapCrossedGeometry CubicGapExceptionalPolePartners
open CubicGapExceptionalContraction CubicGapExceptionalBadDirections

theorem normalize {K : Type} [Field K] (F : Coefficients) (x y : K) (yn : y≠0) :
    chart F x y 3=y^3*chart F (x/y) 1 3 := by
  simpa [CubicPath.scale,show y*(x/y)=x by field_simp] using congrFun (chartScale F y (x/y) 1) 3

theorem atInfinity {K : Type} [Field K] [CharZero K] (F : Coefficients) (top : F 0 3≠0)
    (x : K) (xn : x≠0) : chart F x 0 3≠0 := by
  have nz : (F 0 3:K)≠0 := by exact_mod_cast top
  simp [chart,TangentPencil.atBinary,nz,xn]

theorem representatives {K : Type} [Field K] [CharZero K] (F : Coefficients) (n : ℤ)
    (top : F 0 3≠0) (finite : Rays F n) (x y s t : K) (σ : Perm)
    (A : x≠0 ∨ y≠0) (B : s≠0 ∨ t≠0)
    (old : chart F x y 3 * chart F s t 3=0) (new : chordDen F n σ x y s t=0) :
    ∃ (u v w z : algebraicClosure ℚ K) (p q : K), p≠0 ∧ q≠0 ∧
      x=p*u ∧ y=p*v ∧ s=q*w ∧ t=q*z := by
  let L := algebraicClosure ℚ K
  by_cases yn : y=0
  · subst y
    have xn := A.resolve_right (fun h => h rfl)
    have right := (mul_eq_zero.mp old).resolve_left (atInfinity F top x xn)
    have tn : t≠0 := by
      intro h; subst t; exact atInfinity F top s (B.resolve_right (fun h => h rfl)) right
    rw [normalize F s t tn] at right
    have hz := rootMem F top (s/t) ((mul_eq_zero.mp right).resolve_left (pow_ne_zero _ tn))
    refine ⟨1,0,⟨s/t,hz⟩,1,x,t,xn,tn,by simp,by simp,?_,by simp⟩
    change s=t*(s/t); field_simp
  by_cases tn : t=0
  · subst t
    have sn := B.resolve_right (fun h => h rfl)
    have left := (mul_eq_zero.mp old).resolve_right (atInfinity F top s sn)
    rw [normalize F x y yn] at left
    have hu := rootMem F top (x/y) ((mul_eq_zero.mp left).resolve_left (pow_ne_zero _ yn))
    refine ⟨⟨x/y,hu⟩,1,1,0,y,s,yn,sn,?_,by simp,by simp,by simp⟩
    change x=y*(x/y); field_simp
  have xp : y*(x/y)=x := by field_simp
  have sp : t*(s/t)=s := by field_simp
  have nd : chordDen F n σ (x/y) 1 (s/t) 1=0 := by
    have h := chordScale F n σ (x/y) 1 (s/t) 1 y t
    rw [xp,sp,mul_one,mul_one,new] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (pow_ne_zero _ yn) (pow_ne_zero _ tn))
  rw [normalize F x y yn,normalize F s t tn] at old
  have od : chart F (x/y) 1 3*chart F (s/t) 1 3=0 := by
    rcases mul_eq_zero.mp old with o|o
    · exact mul_eq_zero_of_left ((mul_eq_zero.mp o).resolve_left (pow_ne_zero _ yn)) _
    · exact mul_eq_zero_of_right _ ((mul_eq_zero.mp o).resolve_left (pow_ne_zero _ tn))
  obtain ⟨ul,wl⟩ := affine_partners F n top finite (x/y) (s/t) σ od nd
  exact ⟨⟨x/y,ul⟩,1,⟨s/t,wl⟩,1,y,t,yn,tn,xp.symm,by simp,sp.symm,by simp⟩

theorem at_pole {K : Type} [Field K] [CharZero K] (F : Coefficients) (n a b c d k : ℤ)
    (top : F 0 3≠0) (finite : Rays F n) (x y s t : K) (σ : Perm)
    (A : x≠0 ∨ y≠0) (B : s≠0 ∨ t≠0)
    (old : chart F x y 3*chart F s t 3=0) (new : chordDen F n σ x y s t=0)
    (apart : ∀ u v : algebraicClosure ℚ K, (u≠0 ∨ v≠0) → chart F u v 3=0 →
      3*(k:algebraicClosure ℚ K)*cubic (a:algebraicClosure ℚ K) b c d u v-
        level (a:algebraicClosure ℚ K) b c d k u v≠0)
    (on : exceptional (a:K) b c d k (x+s) (y+t) (x-s) (y-t)=0) :
    (x-s)/(y-t)∈algebraicClosure ℚ K := by
  obtain ⟨u,v,w,z,p,q,pn,qn,rfl,rfl,rfl,rfl⟩ := representatives F n top finite x y s t σ A B old new
  let L := algebraicClosure ℚ K
  have ofPole (l : K) (h : l≠0) (i j : L) (p0 : chart F (l*i) (l*j) 3=0) : chart F i j 3=0 := by
    have eqn := congrFun (chartScale F l (i:K) j) 3
    rw [p0] at eqn
    have ev := (mul_eq_zero.mp eqn.symm).resolve_left (pow_ne_zero _ h)
    apply Subtype.ext
    simpa [chart,TangentPencil.atBinary] using ev
  rcases mul_eq_zero.mp old with h|h
  · apply slope_algebraic a b c d k u v w z _ p q pn on
    apply apart _ _ _ (ofPole _ pn _ _ h)
    by_contra! both
    simp [both.1,both.2] at A
  · have rev : exceptional (a:K) b c d k (q*w+p*u) (q*z+p*v) (q*w-p*u) (q*z-p*v)=0 := by
      unfold exceptional level CubicGapExceptionalContraction.polar at on ⊢; linear_combination -on
    have diff (i j : K) : i-j= -(j-i) := by ring
    rw [diff (p*u),diff (p*v),neg_div_neg_eq]
    apply slope_algebraic a b c d k w z u v _ q p qn rev
    apply apart _ _ _ (ofPole _ qn _ _ h)
    by_contra! both
    simp [both.1,both.2] at B

#print axioms representatives
#print axioms at_pole
end ThreeCubesResearch.CubicGapExceptionalProjectivePartners
