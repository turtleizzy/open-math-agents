import Dec29ICNBack

/-! Rows at denominator three and their integral norm orientation. -/
namespace ThreeCubesResearch.ICN

structure Third (n t s u d : ℤ) : Prop where
  pair : t+s=3*u
  eq : n=u^3-d*t*s
  cp : IsCoprime t s
  unit : ¬(3:ℤ)∣t
  high : Large (27*|n|) t s

variable {n t s x y u d v b : ℤ} {k : ℕ}

theorem Third.right (h : Third n t s u d) : ¬ (3:ℤ)∣s := by
  have g := h.pair
  have z := h.unit
  omega

theorem Third.hesse (h : Third n t s u d) :
    27*n=t^3+s^3+9*t*s*(u-3*d) := by
  have p := h.pair
  rw [h.eq,show t=3*u-s by omega]
  ring

theorem Third.norm (h : Third n t s u d) :
    n=(u-3*d)^3+d*((3*d-s)^2-(3*d-s)*(t-3*d)+(t-3*d)^2) := by
  have p := h.pair
  rw [h.eq,show t=3*u-s by omega]
  ring

theorem Third.plane (h : Third n t s u d) :
    (t-3*d)-(3*d-s)=3*((u-3*d)+d) := by
  have := h.pair
  omega

theorem Third.flip (h : Third n t s u d) : Third (-n) (-t) (-s) (-u) (-d) := by
  refine ⟨by have := h.pair;omega,by rw [h.eq];ring,?_,by simpa using h.unit,?_⟩
  · obtain ⟨i,j,e⟩ := h.cp
    exact ⟨-i,-j,by linear_combination e⟩
  obtain ⟨a,c,g,f⟩ := h.high
  exact ⟨by simpa using a,by simpa using c,by simpa using g,by simpa [size] using f⟩

theorem third_of_adj (hn : 0 < n) (a : Adj (27*n) (27*n) t s)
    (g : Large (27*n) t s) (e : (3:ℤ)∣t+s) (v : ¬ (3:ℤ)∣t) :
    ∃ u d, Third (-n) t s u d := by
  obtain ⟨u,hu⟩ := e
  have w : ¬ (3:ℤ)∣s := by omega
  have c := (show Prime (3:ℤ) by norm_num)
  have cp : IsCoprime (3:ℤ) (t*s) :=
    (c.coprime_iff_not_dvd.mpr v).mul_right (c.coprime_iff_not_dvd.mpr w)
  obtain ⟨r,hr⟩ := (show Adj (27*n) (27*n*1) t s by simpa using a).trace
  unfold wall at hr
  have j : t*s*(r+9*u)=27*(u^3+n) := by
    rw [show t=3*u-s by omega] at hr ⊢
    linear_combination -hr
  have m : (3:ℤ)^3∣t*s*(r+9*u) := ⟨u^3+n,by linear_combination j⟩
  obtain ⟨d,hd⟩ := (cp.pow_left (m:=3)).dvd_of_dvd_mul_left m
  refine ⟨u,d,hu,?_,a.cp,v,?_⟩
  · rw [hd] at j
    linarith
  rw [abs_neg,abs_of_pos hn]
  exact g

theorem cast_three (e : (t:Mark k)=x) : (t:ZMod 3)=(x:ZMod 3) := by
  have i := congrArg (red k) e
  simpa only [map_intCast] using i

theorem negative_thirds (hn : 0 < n) (w : PrimeInput (27*n) k)
    (a : ¬ (3:ℤ)∣x) (b : (3:ℤ)∣x+y) (B : ℤ) :
    ∃ t s u d, Third (-n) t s u d ∧ B < |s| ∧ (t:Mark k)=x ∧ (s:Mark k)=y := by
  have x0 : (x:ZMod 3)≠0 := fun e => a ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp e)
  have y0 : (y:ZMod 3)= -(x:ZMod 3) := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (x+y) 3).mpr b
    rw [Int.cast_add] at e
    linear_combination e
  have v : Admissible (27*n) (x:Mark k) y :=
    ⟨⟨9*n,by ring⟩,by rw [map_intCast];exact x0,by rw [map_intCast,map_intCast];exact y0⟩
  obtain ⟨t,s,h,l,g,tx,sy⟩ := marked_pair w (by omega) v B
  have t0 : ¬ (3:ℤ)∣t := by
    intro d
    apply x0
    rw [←cast_three tx]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).mpr d
  have e : (3:ℤ)∣t+s := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_add,cast_three tx,cast_three sy,y0,add_neg_cancel]
  obtain ⟨u,d,f⟩ := third_of_adj hn h l e t0
  exact ⟨t,s,u,d,f,g,tx,sy⟩

theorem thirds (hn : n≠0) (w : PrimeInput (27*|n|) k)
    (a : ¬ (3:ℤ)∣x) (b : (3:ℤ)∣x+y) (B : ℤ) :
    ∃ t s u d, Third n t s u d ∧ B < |s| ∧ (t:Mark k)=x ∧ (s:Mark k)=y := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_of_neg h] at w
    simpa only [neg_neg] using negative_thirds (neg_pos.mpr h) w a b B
  rw [abs_of_pos h] at w
  obtain ⟨t,s,u,d,f,g,tx,sy⟩ := negative_thirds h w (x:= -x) (y:= -y)
    (by simpa using a) (by omega) B
  have j := f.flip
  rw [neg_neg] at j
  exact ⟨-t,-s,-u,-d,j,by simpa using g,by rw [Int.cast_neg,tx,Int.cast_neg,neg_neg],
    by rw [Int.cast_neg,sy,Int.cast_neg,neg_neg]⟩

#print axioms Third.hesse
#print axioms Third.norm
#print axioms thirds
end ThreeCubesResearch.ICN
