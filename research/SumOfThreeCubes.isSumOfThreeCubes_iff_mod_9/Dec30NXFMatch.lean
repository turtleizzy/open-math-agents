import Dec30NXFCRT

/-! The degree forty-two identity gives a common local cube multiplier at every level divisible by three just once. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree42

variable {w f g s x : ℤ}

structure Scale (w s : ℤ) : Prop where
  near : 9 ∣ s-w^2
  far : w ∣ s-1

theorem scale (hw : w%3=1) : Scale w (w^2+(w-1)^2) := by
  let t := w/3
  have e : w=1+3*t := by unfold t; omega
  exact ⟨⟨t^2,by rw [e];ring⟩,⟨2*w-2,by ring⟩⟩

theorem one (hw : w%9=1) : Scale w 1 := by
  have k : 9 ∣ w-1 := by omega
  exact ⟨by rw [show 1-w^2=(w-1)*(-w-1) by ring];exact dvd_mul_of_dvd_left k _,by simp⟩

theorem Scale.ram (t : Scale w s) (hw : w%3=1) (e : 9 ∣ x-w) :
    Local 3 (s*x) := by
  have i : s ≡ w^2 [ZMOD 9] := (Int.modEq_iff_dvd.mpr t.near).symm
  have j : x ≡ w [ZMOD 9] := (Int.modEq_iff_dvd.mpr e).symm
  have a := i.mul j
  rw [← pow_succ] at a
  exact three (Int.modEq_iff_dvd.mp (a.trans (cube_one hw)).symm)

theorem Data.cover (d : Data w f g) (t : Scale w s) :
    Local (3*w) (s*A w f) ∧ Local (3*w) (s*B g) ∧ Local (3*w) (s*C w f g) := by
  obtain ⟨i,j,k⟩ := d.at_nine
  obtain ⟨p,q,r⟩ := d.tame
  have cp : IsCoprime 3 w := ⟨-(w/3),1,by have := d.hw;omega⟩
  have c9 : IsCoprime 9 w := by simpa using (cp.pow_left (m:=2))
  have e := away t.far cp
  refine ⟨(t.ram d.hw i).crt (e.mul ((away_cube p c9 cp).scale w)) cp,
    (t.ram d.hw j).crt (e.mul (away_cube q c9 cp)) cp,
    (t.ram d.hw k).crt (e.mul ?_) cp⟩
  simpa using (away_cube r c9 cp).neg

theorem Data.primitive (d : Data w f g) : Primitive (A w f) (B g) (C w f g) := by
  obtain ⟨u,hu⟩ := d.at_nine.2.1
  obtain ⟨v,hv⟩ := d.tame.2.1
  have cp : IsCoprime 3 w := ⟨-(w/3),1,by have := d.hw;omega⟩
  have i : IsCoprime (B g) 3 :=
    ⟨1,-(w/3)-3*u,by have := d.hw;omega⟩
  have j : IsCoprime (B g) w := by
    rw [show B g=3^6+v*w by linear_combination hv]
    exact cp.pow_left.add_mul_right_left _
  obtain ⟨a,b,e⟩ := i.mul_right j
  exact ⟨b,a+b,b,by linear_combination e+b*d.row.level⟩

#print axioms Data.cover
#print axioms Data.primitive
end Toric.Degree42

end ThreeCubesResearch.NX
