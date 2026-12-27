import Dec27FourLift

/-! A line in the two slope parameters, chosen so all bad residual
directions of the diagonal demand only cube roots of the target. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine
open ResidualPadic ReciprocalPlane.Turn PairSumFibers

variable {n s u v : ℤ} {p : ℕ} [Fact p.Prime]

theorem shape (h : 3*v=1+u) : 3*B u v=8*u-1 ∧ 3*m u v=8*u^2+1 := by
  unfold m B
  constructor
  · linear_combination (9*u-3*v-1)*h
  · linear_combination (3*v-u+1)*h

theorem swap_root (h : 3*v=1+u)
    (hz : ((A u v:ℤ):ZMod p)=0 ∨ ((B u v:ℤ):ZMod p)=0 ∨
      ((m u v:ℤ):ZMod p)=0) : ∃ a : ZMod p, a^3=u := by
  have hl := congrArg (Int.cast : ℤ → ZMod p) h
  have hb := congrArg (Int.cast : ℤ → ZMod p) (shape h).1
  have hm := congrArg (Int.cast : ℤ → ZMod p) (shape h).2
  push_cast at hl hb hm
  rcases hz with ha | he | he
  · unfold A at ha
    rw [Int.cast_mul] at ha
    rcases mul_eq_zero.mp ha with hu | hv
    · exact ⟨0,by rw [hu];ring⟩
    · exact ⟨-1,by linear_combination hl-3*hv⟩
  · refine ⟨4*(u:ZMod p),?_⟩
    linear_combination ((8*(u:ZMod p)+1)*u)*(3*he-hb)
  · refine ⟨-2*(u:ZMod p),?_⟩
    linear_combination (u:ZMod p)*(hm-3*he)

theorem multiple (hp : p≠3) (hn : (n:ZMod p)=0)
    (hs : (s:ZMod p)=1) (hu : u=n*s^3) (h : 3*v=1+u) : Has ℤ_[p] n u v := by
  have hl := congrArg (Int.cast : ℤ → ZMod p) h
  have hm := congrArg (Int.cast : ℤ → ZMod p) (shape h).2
  have he : (u:ZMod p)=0 := by rw [hu];simp [hn]
  push_cast at hl hm
  simp only [he,zero_pow (by decide : 2≠0),mul_zero,zero_add,add_zero] at hl hm
  have h3 : (3:ZMod p)≠0 := by
    simpa using prime_ne_zero (p:=p) (q:=3) (by decide) hp
  have hv : (v:ZMod p)≠0 := by intro e;rw [e,mul_zero] at hl;exact zero_ne_one hl
  have hm0 : ((m u v:ℤ):ZMod p)≠0 := by
    intro e
    rw [e,mul_zero] at hm
    exact zero_ne_one hm
  obtain ⟨k,hk⟩ := simple (p:=p) (s^3*v*m u v^2) (-1) 3 (by
    push_cast
    rw [hs]
    linear_combination (3*((m u v:ℤ):ZMod p))^2*hl+(3*((m u v:ℤ):ZMod p)+1)*hm)
    (by push_cast;rw [hs];simp [h3,hv,hm0])
  refine ⟨k,0,?_⟩
  unfold F A m
  unfold m at hk
  rw [hu] at hk ⊢
  push_cast at hk ⊢
  linear_combination (n:ℤ_[p])*hk

theorem at_large (hp : 11≤p) (hn : (n:ZMod p)≠0)
    (hs : (s:ZMod p)=0 → ∃ a : ZMod p, a^3=n)
    (hu : u=n*s^3) (h : 3*v=1+u) : Has ℤ_[p] n u v := by
  by_cases hz : ((A u v:ℤ):ZMod p)=0 ∨ ((B u v:ℤ):ZMod p)=0 ∨
      ((m u v:ℤ):ZMod p)=0
  · apply by_root (by omega) hn
    by_cases hs0 : (s:ZMod p)=0
    · exact hs hs0
    obtain ⟨a,ha⟩ := swap_root h hz
    refine ⟨a/s,?_⟩
    rw [div_pow,ha,hu,Int.cast_mul,Int.cast_pow,div_eq_iff (pow_ne_zero 3 hs0)]
  push Not at hz
  exact by_regular hp hn hz.1 hz.2.1 hz.2.2

end ThreeCubesResearch.RaySufficiency.HesseLine
