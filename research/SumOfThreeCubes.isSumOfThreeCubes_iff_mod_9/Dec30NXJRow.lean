import Dec30NXJProduce

/-! A primitive toric point with individual cube residues at every power of the level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Seven

def A (w f : ℤ) := q w*f^2
def B (w g : ℤ) := p w^3*g^2
def C (w f g : ℤ) := -q w^2*f*g
def D (w f g : ℤ) := -p w*q w*f*g

variable {w f g : ℤ}

theorem Frame.row (i : Frame w f g) :
    Row (3*w) (A w f) (B w g) (C w f g) (D w f g) := by
  constructor
  · unfold A B C
    have e := i.e
    unfold form at e
    linear_combination e
  unfold A B C D
  ring

theorem q_w (w : ℤ) : w ∣ q w-1 := by
  exact ⟨-4*4096^2-8*4096^4*w,by unfold q Q t;ring⟩

theorem Frame.res (i : Frame w f g) :
    9 ∣ A w f-1 ∧ 9 ∣ B w g-1 ∧ 9 ∣ C w f g-1 := by
  have j : (w:ZMod 9)=7 := by
    exact (show (w:ZMod 9)=((7:ℤ):ZMod 9) from
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr i.hw).trans (by norm_num)
  have r : (p w:ZMod 9)=1 := by unfold p t;push_cast;rw [j];decide
  have l : (q w:ZMod 9)=4 := by unfold q Q t;push_cast;rw [j];decide
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp ?_⟩
  · unfold A;push_cast;rw [i.f9,l];decide
  · unfold B;push_cast;rw [r,i.g9];decide
  unfold C;push_cast;rw [i.f9,i.g9,l];decide

theorem Frame.primitive (i : Frame w f g) : Primitive (A w f) (B w g) (C w f g) := by
  obtain ⟨j,k⟩ := q_w w
  obtain ⟨m,u⟩ := i.fw
  obtain ⟨n,v⟩ := i.res.1
  have x : IsCoprime (q w) w := ⟨1,-j,by linear_combination k⟩
  have y : IsCoprime f w := ⟨729,-m,by linear_combination u⟩
  have z : IsCoprime (A w f) 3 := ⟨1,-3*n,by linear_combination v⟩
  have c : IsCoprime (A w f) (3*w) := z.mul_right (x.mul_left y.pow_left)
  obtain ⟨l,r,t⟩ := c
  exact ⟨l+r,r,r,by linear_combination t+r*i.row.level⟩

theorem Frame.local (i : Frame w f g) :
    Local (3*w) (A w f) ∧ Local (3*w) (B w g) ∧ Local (3*w) (C w f g) := by
  have cp : IsCoprime 3 w := ⟨-(w/3),1,by have := i.hw;omega⟩
  have c : IsCoprime 9 w := by simpa using (cp.pow_left (m:=2))
  have U {x : ℤ} (a : w ∣ 729*x-1) : Local w x :=
    Local.unscale (away (by simpa using a) cp) c
  have v := away (q_w w) cp
  have r := U i.fw
  have s := U i.gw
  obtain ⟨j,k,m⟩ := i.res
  refine ⟨(three j).crt ?_ cp,(three k).crt ?_ cp,(three m).crt ?_ cp⟩
  · unfold A;rw [sq];exact v.mul (r.mul r)
  · unfold B;rw [sq];exact (s.mul s).scale _
  unfold C
  rw [sq]
  exact (((v.mul v).neg).mul r).mul s

#print axioms Frame.row
#print axioms Frame.primitive
#print axioms Frame.local
end Toric.Seven

end ThreeCubesResearch.NX
