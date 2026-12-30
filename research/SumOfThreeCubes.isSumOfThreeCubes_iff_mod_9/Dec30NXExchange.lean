import Dec30NXAtThree

/-! The first inverse exchange with p=2/n and q=8n, carried out over the integers. -/

namespace ThreeCubesResearch.NX
open ICN

set_option maxHeartbeats 2000000

namespace Exchange

variable {m : ℕ} {n t y r B : ℤ}

structure Pair (n B t : ℤ) : Prop where
  hn : 0<n
  ht : 8*n<t
  t9 : 9 ∣ t^3-n
  hB : 0<B
  large : Large (8*n) B t
  db : B ∣ t^3+8*n
  dt : t ∣ n*B^3+2
  cp : IsCoprime B (3*t)
  oddB : B ≡ 1 [ZMOD 2]

private theorem first_div (v : Path m (8*n) (32*n^3) t y r)
    (hb : y*B=t^3+8*n) : t ∣ n*B^3+2 := by
  apply (v.adj.cp.pow_right (n:=3)).dvd_of_dvd_mul_left
  obtain ⟨k,hk⟩ := v.adj.second
  refine ⟨2*k+n*t^2*((y*B)^2+y*B*(8*n)+(8*n)^2),?_⟩
  linear_combination 2*hk + n*((y*B)^2+y*B*(8*n)+(8*n)^2)*hb

private theorem odd_of_eq (h : IsCoprime t (8*n)) (hb : y*B=t^3+8*n) :
    B ≡ 1 [ZMOD 2] := by
  obtain ⟨u,w,hw⟩ := h
  have e := congrArg (fun z : ℤ => (z:ZMod 2)) hw
  have b := congrArg (fun z : ℤ => (z:ZMod 2)) hb
  push_cast at e b
  change B ≡ 1 [ZMOD ((2:ℕ):ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_one]
  have f : ∀ t' n' u' w' B' y' : ZMod 2,
      u'*t'+w'*(8*n')=1 → y'*B'=t'^3+8*n' → B'=1 := by decide +kernel
  exact f _ _ _ _ _ _ e b

private theorem cp_of_eq (h : IsCoprime t (8*n)) (hb : y*B=t^3+8*n)
    (w : wall (32*n^3) (8*n*(32*n^3)) t y r)
    (ht : (t:F)=n) (hy : (y:F)=0) (hr : (r:F)=1)
    (h3 : (n:F) ≠ 0) (hY : y ≠ 0) : IsCoprime B (3*t) := by
  have e : 32*n^3*B=t*r-y^2 := by
    apply mul_left_cancel₀ hY
    unfold wall at w
    linear_combination w+(32*n^3)*hb
  have b := congrArg (fun z : ℤ => (z:F)) e
  push_cast at b
  rw [ht,hy,hr,mul_one,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at b
  have f : (B:F) ≠ 0 := by
    intro z
    rw [z,mul_zero] at b
    exact h3 b.symm
  have g : (B:F)^2=1 := (by decide : ∀ a:F, a≠0 → a^2=1) _ f
  have i : ((B^2-1:ℤ):F) = 0 := by push_cast;rw [g,sub_self]
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp i
  apply IsCoprime.mul_right
  · exact ⟨B,-l,by norm_num at hl;linear_combination hl⟩
  obtain ⟨u,z,hz⟩ := h
  exact ⟨z*y,u-z*t^2,by linear_combination hz+z*hb⟩


theorem supply (hn : 0<n) (h9 : 9 ∣ n^2-1) (Z : ℤ) :
    ∃ B t : ℤ, Pair n B t ∧ Z<t := by
  have n3 : (n:F) ≠ 0 := by
    have h : 3 ∣ n^2-1 := dvd_trans (by norm_num : (3:ℤ) ∣ 9) h9
    have f := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^2-1) 3).mpr h
    push_cast at f
    intro w
    rw [w] at f
    exact (by decide : (0:F)^2-1 ≠ 0) f
  have ep : ((8*n:ℤ):F) = -n := by
    push_cast
    exact (by decide : ∀ u : F, 8*u= -u) _
  have eh : ((32*n^3:ℤ):F) = -n := by
    push_cast
    exact (by decide : ∀ u : F, 32*u^3= -u) _
  have hh : 1≤32*n^3 := by have : 0<32*n^3 := by positivity
                           omega
  obtain ⟨m,t,y,r,hm,v,ht,hy,lt,et,ey,er⟩ :=
    positive_seed (by omega : 2 ≤ 8*n) hh n3 ep eh Z
  obtain ⟨B,hb⟩ := v.adj.first
  have hB : 0<B := pos_of_mul_pos_right (show 0<y*B by rw [←hb];positivity) hy.le
  have L := v.large hm
  have tg := L.above
  rw [abs_of_pos ht] at tg
  have gt : 9 ∣ t^3-n := by
    have d : ((t-n:ℤ):F)=0 := by push_cast;rw [et,sub_self]
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp d
    norm_num at hk
    obtain ⟨l,hl⟩ := h9
    refine ⟨3*k^3+3*n*k^2+n^2*k+n*l,?_⟩
    linear_combination (t^2+t*(n+3*k)+(n+3*k)^2)*hk + n*hl
  have c := v.adj.coeff.of_isCoprime_of_dvd_right (dvd_mul_right (8*n) (32*n^3))
  exact ⟨B,t,⟨hn,tg,gt,hB,L.next (by omega) hb.symm,⟨y,by rw [hb,mul_comm]⟩,
    first_div v hb.symm,cp_of_eq c hb.symm v.trace et ey er n3 hy.ne',
    odd_of_eq c hb.symm⟩,lt⟩

#print axioms supply
#print axioms first_div
#print axioms odd_of_eq
#print axioms cp_of_eq

end Exchange

end ThreeCubesResearch.NX
