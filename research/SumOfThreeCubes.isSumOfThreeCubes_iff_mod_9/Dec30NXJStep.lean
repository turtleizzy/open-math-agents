import Dec30NXJData

/-! Each integral step consumes one factor of 4096 from the value represented by the binary form. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Seven

def form (w f g : ℤ) := q w*f^2-q w^2*f*g+p w^3*g^2

structure Step (w u k f g F G : ℤ) : Prop where
  l : 4096*F=4096*u*f+p w^3*k*g
  r : 4096*G=4096*u*g+q w*k*(q w*g-f)

variable {w u k f g F G m : ℤ}

theorem step (u k : ℤ) (a : 4096*m ∣ p w^3) (b : 4096*m ∣ q w*g-f) :
    ∃ F G, Step w u k f g F G ∧ m ∣ F-u*f ∧ m ∣ G-u*g ∧ m ∣ q w*G-F := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  refine ⟨u*f+m*x*k*g,u*g+m*q w*k*y,⟨?_,?_⟩,
    ⟨x*k*g,by ring⟩,⟨q w*k*y,by ring⟩,⟨4096*u*y+q w^2*k*y-x*k*g,?_⟩⟩
  · linear_combination -k*g*i
  · linear_combination -q w*k*j
  linear_combination u*j

theorem Step.form (s : Step w u k f g F G) (i : UnitAt w u k) :
    4096*Seven.form w F G=Seven.form w f g := by
  apply mul_left_cancel₀ (show (4096:ℤ)≠0 by decide)
  rw [show 4096*(4096*Seven.form w F G)=Seven.form w (4096*F) (4096*G) by
    unfold Seven.form;ring,s.l,s.r]
  unfold Seven.form
  linear_combination (q w*f^2-q w^2*f*g+p w^3*g^2)*i.det

theorem Step.mod9 (s : Step w u k f g F G) (i : UnitAt w u k) :
    (F:ZMod 9)=f+5*g ∧ (G:ZMod 9)=g+4*5*(4*g-f) := by
  have a := congrArg (Int.cast (R:=ZMod 9)) s.l
  have b := congrArg (Int.cast (R:=ZMod 9)) s.r
  have h : (w:ZMod 9)=7 := by
    exact (show (w:ZMod 9)=((7:ℤ):ZMod 9) from
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr i.hw).trans (by norm_num)
  have j : (u:ZMod 9)=1 := by
    exact (show (u:ZMod 9)=((1:ℤ):ZMod 9) from
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr i.u9).trans (by norm_num)
  have v : (k:ZMod 9)=5 := by
    exact (show (k:ZMod 9)=((5:ℤ):ZMod 9) from
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr i.k9).trans (by norm_num)
  have r : (p w:ZMod 9)=1 := by unfold p t;push_cast;rw [h];decide
  have l : (q w:ZMod 9)=4 := by unfold q Q t;push_cast;rw [h];decide
  push_cast at a b
  rw [r,j,v,show (4096:ZMod 9)=1 by decide] at a
  rw [l,j,v,show (4096:ZMod 9)=1 by decide] at b
  exact ⟨by linear_combination a,by linear_combination b⟩

#print axioms step
#print axioms Step.form
#print axioms Step.mod9
end Toric.Seven

end ThreeCubesResearch.NX
