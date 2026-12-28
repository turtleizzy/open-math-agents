import Dec27GEOrbitReach

/-! Allow a variable positive coefficient and transport both integral quotients. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {n B x y l p u : ℤ}

structure Pair (n B x y l p u : ℤ) : Prop where
  first : -(n^2+x^3)=y*p
  second : B*p^3-n=x*u
  trace : B*n^3*p=y^2-l*x
  cop : IsCoprime u p
  dvd : u*p∣u^3+B*p^3-n

theorem pair (hxy : IsCoprime x y) (hxn : IsCoprime x n)
    (hyn : IsCoprime y (B*n^3)) (hy : y≠0)
    (rel : l*x*y=B*n^3*(n^2+x^3)+y^3) :
    ∃ p u : ℤ, Pair n B x y l p u := by
  have h : y∣ -(n^2+x^3) :=
    hyn.dvd_of_dvd_mul_left ⟨y^2-l*x,by linear_combination rel⟩
  obtain ⟨p,hp⟩ := h
  have tr : B*n^3*p=y^2-l*x := by
    apply mul_left_cancel₀ hy
    linear_combination rel-B*n^3*hp
  have hu' : x∣B*p^3-n := by
    apply (show IsCoprime x (y^3) from hxy.pow_right).dvd_of_dvd_mul_left
    refine ⟨-B*x^2*((y*p)^2-y*p*n^2+n^4)-n*(l*y-B*n^3*x^2),?_⟩
    linear_combination n*rel-B*((y*p)^2-y*p*n^2+n^4)*hp
  obtain ⟨u,hu⟩ := hu'
  have hn : IsCoprime p n := by
    have h : IsCoprime (x^3) n := hxn.pow_left
    have d := (h.mul_add_left_left n).neg_left
    rw [←sq,hp] at d
    exact d.of_mul_left_right
  have hx : IsCoprime p x := by
    have h : IsCoprime (n^2) x := hxn.symm.pow_left
    have d := (h.add_mul_left_left (x^2)).neg_left
    rw [show x*x^2=x^3 by ring,hp] at d
    exact d.of_mul_left_right
  have cp : IsCoprime u p := by
    have d := hn.symm.neg_left.mul_add_left_left (B*p^2)
    rw [show p*(B*p^2)+ -n=B*p^3-n by ring,hu] at d
    exact d.of_mul_left_right
  have dp : p∣u^3-n := by
    apply (show IsCoprime p (x^3) from hx.pow_right).dvd_of_dvd_mul_left
    refine ⟨B*p^2*((x*u)^2-x*u*n+n^2)+n*y,?_⟩
    linear_combination n*hp-((x*u)^2-x*u*n+n^2)*hu
  obtain ⟨z,hz⟩ := dp
  exact ⟨p,u,hp,hu,tr,cp,cp.mul_dvd
    ⟨u^2+x,by linear_combination hu⟩ ⟨z+B*p^2,by linear_combination hz⟩⟩

variable {w e H M : ℤ} {K L : ℕ}

private theorem cancel {a x y : ℤ} (cp : IsCoprime M a) (h : a*x ≡ a*y [ZMOD M]) :
    x ≡ y [ZMOD M] := by
  rw [Int.modEq_iff_dvd,←mul_sub] at h
  exact Int.modEq_iff_dvd.mpr (cp.dvd_of_dvd_mul_left h)

theorem Pair.good (q : Pair n B x y l p u) (cp : IsCoprime M (B*n^3))
    (a : x ≡ -1 [ZMOD M]) (b : y ≡ -w [ZMOD M])
    (c : l ≡ B*n^3*e-w^2 [ZMOD M]) : p ≡ e [ZMOD M] := by
  apply cancel cp
  rw [q.trace]
  convert (b.pow 2).sub (c.mul a) using 1
  ring

theorem Pair.bad (q : Pair n B x y l p u) (cp : IsCoprime M w) (h : e*w=n^2-1)
    (a : x ≡ -1 [ZMOD M]) (b : y ≡ -w [ZMOD M]) : p ≡ e [ZMOD M] := by
  apply cancel cp.neg_right
  apply (b.mul_right p).symm.trans
  rw [←q.first]
  convert ((a.pow 3).add_left (n^2)).neg using 1
  linear_combination -h

theorem Pair.move (q : Pair n B x y l p u) (he : e=1 ∨ e= -1)
    (a : x ≡ -1 [ZMOD M]) (b : p ≡ e [ZMOD M]) :
    u ≡ n-B*e [ZMOD M] := by
  have h := (a.mul_right u).symm
  rw [←q.second] at h
  have t := h.trans (((b.pow 3).mul_left B).sub_right n)
  convert t.neg using 1 <;> rcases he with rfl|rfl <;> ring

structure Anchored (n B e H p u : ℤ) (r : State ℤ) (K L : ℕ) : Prop where
  pair : Pair n B r.x r.y r.l p u
  neg : r.x<0
  tall : H< |r.x|
  order : |r.y| ≤ |r.x|
  pK : p ≡ e [ZMOD (K:ℤ)]
  pL : p ≡ e [ZMOD (L:ℤ)]
  uK : u ≡ n-B*e [ZMOD (K:ℤ)]
  uL : u ≡ n-B*e [ZMOD (L:ℤ)]

def initialState (n B w e : ℤ) : State ℤ :=
  ⟨n^2,B*n^3,-1,-w,B*n^3*e-w^2⟩

theorem anchored (hn : 1<n) (hb : 4≤B*n^3) (big : 3*|w| +2<B*n^3)
    (he : e=1 ∨ e= -1) (hw : w≠0) (ew : e*w=n^2-1)
    (hk : 0<K) (hl : 0<L) (ck : IsCoprime (K:ℤ) (n^2*(B*n^3)))
    (cw : IsCoprime w (n^2*(B*n^3))) (dz : (L:ℤ)∣n^2*(B*n^3))
    (uz : IsCoprime w (L:ℤ)) (hh : 0≤H) :
    ∃ (r : State ℤ) (p u : ℤ), Anchored n B e H p u r K L := by
  let s := initialState n B w e
  have v : s.Valid := by
    dsimp [s,initialState,Valid]
    linear_combination B*n^3*ew
  have ha : 0<s.a := by change 0<n^2;positivity
  have dw : w∣1-s.a := ⟨-e,by change 1-n^2=w* -e;linear_combination ew⟩
  obtain ⟨j,r,h,g,a,b⟩ := reach v rfl rfl ha hb big hw dw K L hk hl ck cw dz uz H
  have f : IsCoprime r.x n := by
    have t := h.strong.first.of_mul_right_left
    rw [h.a] at t
    change IsCoprime r.x (n^2) at t
    rw [sq] at t
    exact t.of_mul_right_left
  have t : IsCoprime r.y (B*n^3) := by
    have t := h.strong.last.of_mul_right_right
    rw [h.b] at t
    exact t
  have rel := h.strong.valid
  unfold Valid at rel
  rw [h.a,h.b] at rel
  dsimp [s,initialState] at rel
  obtain ⟨p,u,q⟩ := pair (l:=r.l) h.strong.pair f t (abs_pos.mp (hh.trans_lt h.ly))
    (by linear_combination rel)
  have x : r.x ≡ -1 [ZMOD (K:ℤ)] := (ZMod.intCast_eq_intCast_iff ..).mp (congrArg State.x g)
  have y : r.y ≡ -w [ZMOD (K:ℤ)] := (ZMod.intCast_eq_intCast_iff ..).mp (congrArg State.y g)
  have l : r.l ≡ B*n^3*e-w^2 [ZMOD (K:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff ..).mp (congrArg State.l g)
  have pK := q.good ck.of_mul_right_right x y l
  have pL := q.bad uz.symm ew a b
  exact ⟨r,p,u,q,h.neg,h.lx,h.strong.ordered,pK,pL,q.move he x pK,q.move he a pL⟩

#print axioms anchored
end ThreeCubesResearch.GURec.State.Shift.Orbit
