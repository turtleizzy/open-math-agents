import Dec26GURecUniversal

/-! Two integral norm factorizations at the fixed level. Each gives
an affine line of integral factors for the corresponding coordinate
progression. -/
namespace ThreeCubesResearch.GURec
open NormGrid

def line (n : ℤ) (U V : Vec ℤ) (t : ℤ) : Vec ℤ :=
  let A := adj n U
  ⟨V.r-t*A.r,V.s-t*A.s,V.t-t*A.t⟩

structure Pair (n s K R : ℤ) (U V : Vec ℤ) : Prop where
  first : N n U=s
  last : N n V=R
  prod : mul n U V=thetaSub K

variable {n s K Q R L t y : ℤ} {U V : Vec ℤ}

theorem Pair.shift (p : Pair n s K R U V) (t : ℤ) :
    mul n U (line n U V t)=thetaSub (K+s*t) := by
  obtain ⟨h,e,f⟩ := p
  obtain ⟨f₁,f₂,f₃⟩ : (mul n U V).r= -K ∧ (mul n U V).s=1 ∧ (mul n U V).t=0 :=
    ⟨congrArg Vec.r f,congrArg Vec.s f,congrArg Vec.t f⟩
  dsimp [mul,N] at h f₁ f₂ f₃
  apply Vec.ext <;> dsimp [line,mul,adj,thetaSub]
  · linear_combination f₁-t*h
  · linear_combination f₂
  · linear_combination f₃

theorem Pair.shift_norm (p : Pair n s K R U V) (hs : s≠0) (t : ℤ) :
    N n (line n U V t)=R-3*K^2*t-3*K*s*t^2-s^2*t^3 := by
  have h := congrArg (N n) (p.shift t)
  have g := congrArg (N n) p.prod
  rw [NormGrid.norm_mul,p.first,norm_theta] at h
  rw [NormGrid.norm_mul,p.first,p.last,norm_theta] at g
  apply mul_left_cancel₀ hs
  linear_combination h-g

theorem Pair.norm_iff (p : Pair n s K R U V) (hs : s≠0) :
    form s K R t y=0 ↔ N n (line n U V t)=y^2-y*(s-y)+(s-y)^2 := by
  rw [p.shift_norm hs]
  unfold form
  constructor <;> intro h <;> linear_combination -h

theorem Lifted.lines (h : Lifted n s K Q R L) :
    ∃ U V W Z : Vec ℤ, Pair n s K R U V ∧ Pair (4*n) K s Q W Z := by
  have hs : s≠0 := abs_pos.mp ((sq_nonneg _).trans_lt h.gap_s)
  have hk : K≠0 := abs_pos.mp ((sq_nonneg _).trans_lt h.gap_K)
  obtain ⟨U,V,a,b,c,_,_⟩ := h.norm_s.split hs (show n-K^3=s*R by linear_combination h.sum)
  obtain ⟨W,Z,d,e,f,_,_⟩ := h.norm_K.split hk (show 4*n-s^3=K*Q by linear_combination h.prod)
  exact ⟨U,V,W,Z,⟨a,b,c⟩,⟨d,e,f⟩⟩

#print axioms Pair.shift
#print axioms Pair.norm_iff
#print axioms Lifted.lines
#print axioms fixed_level
end ThreeCubesResearch.GURec
