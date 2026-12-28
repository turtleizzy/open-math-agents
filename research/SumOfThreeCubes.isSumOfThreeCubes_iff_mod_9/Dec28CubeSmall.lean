import Dec28CubeResidue

/-! The small-prime checks after the two cubic lifts. -/
namespace ThreeCubesResearch.CubeFactor

variable {n m v r : ℤ}

theorem seed_nine (n m : ℤ) : (seed n m:ZMod 9)=0 := by
  simp [seed,show (27:ZMod 9)=0 by decide]

theorem nine (ha : AtNine n m) (hv : n*m=3*v)
    (hr : n=leading (seed n m) v^3 + factor (seed n m)^3*r) :
    Good9 r := by
  have hu := seed_nine n m
  let u := seed n m
  have hd : (factor u:ZMod 9)=1 := by
    obtain ⟨c,hc⟩ := factor_unit u
    simp [hc,u,hu]
  have hg : (expandRoot u:ZMod 9)=1 := by
    simp only [expandRoot,first,second,layer,P,arg]
    push_cast
    rw [show (u:ZMod 9)=0 from hu]
    decide
  have hx : (leading u v:ZMod 9)=v*1*5 := by
    unfold leading P grown
    push_cast
    rw [hg,show (u:ZMod 9)=0 from hu]
    congr 1
  have hv' : (n:ZMod 9)*m=3*v := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) hv
  have hn := congrArg (Int.cast : ℤ → ZMod 9) hr
  push_cast at hn
  rw [hx,hd,one_pow,one_mul] at hn
  rw [show (r:ZMod 9)=n-(v*1*5)^3 by linear_combination -hn]
  exact ha.2 v hv'

theorem seven (ha : AtSeven n m) (hv : n*m=3*v)
    (hr : n=leading (seed n m) v^3 + factor (seed n m)^3*r) :
    (factor (seed n m):ZMod 7)≠0 ∧ Good7 r := by
  let u := seed n m
  let w : ZMod 7 := 27*(n:ZMod 7)^2*m^3*2^3
  have a : (arg u:ZMod 7)=0 := by
    unfold arg
    push_cast
    rw [show (2810384252928:ZMod 7)=0 by decide,zero_mul]
  have h : (layer u:ZMod 7)=1 := by simp [layer,show (3855122432:ZMod 7)=0 by decide]
  have g : (expandRoot u:ZMod 7)=2 := by
    unfold expandRoot first second P
    push_cast
    rw [a,h]
    decide
  have j : (grown u:ZMod 7)=w := by
    simp only [grown,Int.cast_mul,Int.cast_pow,g]
    simp [u,w,seed]
  have hd : (factor u:ZMod 7)=1-w := by simp [factor,h,j]
  have hx : (leading u v:ZMod 7)=v*2*(2*w^2) := by
    simp [leading,P,g,j,show (7:ZMod 7)=0 by decide,show (14:ZMod 7)=0 by decide]
  have hn := congrArg (Int.cast : ℤ → ZMod 7) hr
  push_cast at hn
  rw [hx,hd] at hn
  refine ⟨hd ▸ ha.1,ha.2 v ?_ r hn⟩
  simpa using congrArg (Int.cast : ℤ → ZMod 7) hv

end ThreeCubesResearch.CubeFactor
