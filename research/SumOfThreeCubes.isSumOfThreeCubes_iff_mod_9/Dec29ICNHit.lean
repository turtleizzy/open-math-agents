import Dec29ICNRun

/-! The backwards exchange supplies Hesse rows with integer last coordinate. -/
namespace ThreeCubesResearch.ICN

def Hesse (n t s z : ℤ) : Prop := n=t^3+s^3+3*t*s*z

structure Hit (n t s z : ℤ) : Prop where
  base : Hesse n t s z
  cop : IsCoprime t s
  high : Large |n| t s

variable {m : ℕ} {p n t s r z : ℤ}

theorem Path.mark_zero (v : Path m p 1 t s r) (hp : (p:F)≠0)
    (j : mark m p 1=(1,1,0)) : (r:F)=0 := by
  have k := v.residue hp (by simp)
  rw [Int.cast_one,j] at k
  exact (mul_eq_zero.mp (congrArg (fun u : State => u.2.2) k)).resolve_left hp

theorem Path.dry_zero (v : Path m p 1 t s r) (hp : (p:F)=0)
    (j : dry m=(-1,1)) : (r:F)=0 := by
  have k := v.at3 hp
  rw [j,Prod.mk.injEq] at k
  have w := congrArg (fun u : ℤ => (u:F)) v.trace
  push_cast at w
  rw [k.1,k.2,hp] at w
  norm_num at w
  exact w

theorem Path.hit (v : Path m p 1 t s r) (hp : 2≤p) (hm : 0 < m)
    (j : (r:F)=0) : ∃ z, Hit (-p) t s z := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp j
  have e := v.trace
  unfold wall at e
  refine ⟨-u,?_,v.adj.cp,?_⟩
  · unfold Hesse
    linear_combination -e - t*s*hu
  rw [abs_neg,abs_of_pos (show 0<p by omega)]
  exact v.large hm

theorem negatives (hp : 2≤p) (m : ℕ) : ∃ t s z, Hit (-p) t s z ∧ (m:ℤ) < |s| := by
  rcases (show ∀ u:F, u=0 ∨ u=1 ∨ u= -1 by decide) p with h|h|h
  · obtain ⟨t,s,r,v⟩ := build (3*m+1) hp (le_refl 1)
    obtain ⟨z,w⟩ := v.hit hp (by omega) (v.dry_zero h (dry_hit m))
    refine ⟨t,s,z,w,?_⟩
    have := v.low
    omega
  · obtain ⟨t,s,r,v⟩ := build (24*(m+1)) hp (le_refl 1)
    have e := v.mark_zero (by rw [h];decide) (by rw [h]; exact plus_hit _)
    obtain ⟨z,w⟩ := v.hit hp (by omega) e
    refine ⟨t,s,z,w,?_⟩
    have := v.low
    omega
  · obtain ⟨t,s,r,v⟩ := build (24*m+12) hp (le_refl 1)
    have e := v.mark_zero (by rw [h];decide) (by rw [h]; exact minus_hit _)
    obtain ⟨z,w⟩ := v.hit hp (by omega) e
    refine ⟨t,s,z,w,?_⟩
    have := v.low
    omega

theorem Hit.flip (v : Hit n t s z) : Hit (-n) (-t) (-s) (-z) := by
  refine ⟨?_,?_,?_⟩
  · unfold Hesse
    have h := v.base
    unfold Hesse at h
    rw [h]
    ring
  · obtain ⟨x,y,h⟩ := v.cop
    exact ⟨-x,-y,by linear_combination h⟩
  · obtain ⟨h,k,e,w⟩ := v.high
    unfold size at w
    refine ⟨by simpa using h,neg_ne_zero.mpr k,by simpa using e,?_⟩
    simpa [size] using w

theorem supply (hn : 2≤|n|) (B : ℤ) : ∃ t s z, Hit n t s z ∧ B < |s| := by
  obtain ⟨t,s,z,v,h⟩ := negatives hn B.toNat
  rcases le_total n 0 with j|j
  · rw [abs_of_nonpos j,neg_neg] at v
    exact ⟨t,s,z,v,by omega⟩
  rw [abs_of_nonneg j] at v
  have u := v.flip
  rw [neg_neg] at u
  exact ⟨-t,-s,-z,u,by rw [abs_neg]; omega⟩

#print axioms supply
#print axioms negatives
#print axioms Path.hit
end ThreeCubesResearch.ICN
