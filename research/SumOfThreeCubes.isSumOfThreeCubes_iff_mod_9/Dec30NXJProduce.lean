import Dec30NXJStep

/-! Two integral steps give a primitive candidate at level three times w for w congruent to seven modulo nine. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Seven

structure Frame (w f g : ℤ) : Prop where
  hw : w%9=7
  e : form w f g=3*w
  f9 : (f:ZMod 9)=4
  g9 : (g:ZMod 9)=8
  fw : w ∣ 729*f-1
  gw : w ∣ 729*g-1

variable {w u k f g F G : ℤ}

theorem start_form (w : ℤ) : form w 1 (h w)=4096^2*(3*w) := by
  unfold form h q Q p t
  ring

theorem mod_w (i : UnitAt w u k) {v : ℤ} (a : w ∣ v-1)
    (b : 4096*w ∣ f-u*v) (c : w ∣ F-u*f) : w ∣ 729*F-1 := by
  obtain ⟨l,j⟩ : w ∣ 27*u-1 := ⟨-4096*P (t w),by linear_combination i.hu⟩
  obtain ⟨m,x⟩ := a
  obtain ⟨n,y⟩ := b
  obtain ⟨r,z⟩ := c
  exact ⟨729*(r+4096*u*n+u^2*m)+l*(27*u+1),by
    linear_combination 729*z+729*u*y+729*u^2*x+(27*u+1)*j⟩

theorem step9 (i : UnitAt w u k) (a : Step w u k 1 (h w) f g) (b : Step w u k f g F G) :
    (F:ZMod 9)=4 ∧ (G:ZMod 9)=8 := by
  have hm : (w:ZMod 9)=7 := by
    exact (show (w:ZMod 9)=((7:ℤ):ZMod 9) from
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr i.hw).trans (by norm_num)
  have m : (h w:ZMod 9)=8 := by unfold h t;push_cast;rw [hm];decide
  obtain ⟨j,r⟩ := a.mod9 i
  obtain ⟨l,q⟩ := b.mod9 i
  rw [l,q,j,r,m,Int.cast_one]
  decide

theorem produce (hw : w%9=7) : ∃ f g, Frame w f g := by
  obtain ⟨u,k,i⟩ := at_level hw
  have x : 4096*(4096*w) ∣ p w^3 := ⟨2^54*w^2,by unfold p t;ring⟩
  have y : 4096*(4096*w) ∣ q w*h w-1 :=
    ⟨-3+12*t w-8*t w^2,by unfold q Q t h;unfold t;ring⟩
  obtain ⟨f,g,a,j,l,m⟩ := step u k x y
  obtain ⟨F,G,b,r,s,_⟩ := step u k ((dvd_mul_left _ _).trans x) m
  obtain ⟨v,z⟩ := step9 i a b
  refine ⟨F,G,hw,?_,v,z,mod_w i (by simp) j r,
    mod_w i (v:=h w) ⟨4096^2,by unfold h t;ring⟩ l s⟩
  have c := a.form i
  rw [start_form] at c
  have d := b.form i
  omega

#print axioms produce
end Toric.Seven

end ThreeCubesResearch.NX
