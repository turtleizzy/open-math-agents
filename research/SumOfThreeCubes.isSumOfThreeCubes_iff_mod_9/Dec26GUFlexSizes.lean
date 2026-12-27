import Dec26GUFlexMove

/-! Two estimates for opposite Pell moves with integer coefficients. -/
namespace ThreeCubesResearch.GUFlex.Moving

structure Size (C v x : ℤ) : Prop where
  pos : 0<x
  small : x<C*v
  big : v<C*x

variable {x y v C : ℤ}

private theorem estimate (hv : 0<v) (hp : v^2<x*y) (hl : x+y<C*v)
    (ha : 0<x) (hb : 0<y) : Size C v x := by
  refine ⟨ha,by omega,?_⟩
  apply lt_of_mul_lt_mul_right _ hv.le
  calc
    v*v = v^2 := by ring
    _ < x*y := hp
    _ < x*(C*v) := mul_lt_mul_of_pos_left (by omega) ha
    _ = C*x*v := by ring

theorem same_sign (hv : 0<v) (hp : v^2<x*y) (hs : 0<x+y) (hl : x+y<C*v) :
    Size C v x ∧ Size C v y := by
  obtain ⟨ha,hb⟩ | ⟨ha,hb⟩ := mul_pos_iff.mp (lt_of_le_of_lt (sq_nonneg v) hp)
  · exact ⟨estimate hv hp hl ha hb,estimate hv (by rwa [mul_comm y]) (by omega) hb ha⟩
  omega

theorem opp_sign (hv : 0<v) (hp : x*y< -(v^2)) (hl : |x-y| < C*v) :
    Size C v |x| ∧ Size C v |y| := by
  have hn : x*y<0 := hp.trans_le (neg_nonpos.mpr (sq_nonneg v))
  have eq : |x| + |y| = |x-y| := by
    obtain ⟨ha,hb⟩ | ⟨ha,hb⟩ := mul_neg_iff.mp hn
    · rw [abs_of_pos ha,abs_of_neg hb,abs_of_pos (show 0<x-y by omega)];ring
    · rw [abs_of_neg ha,abs_of_pos hb,abs_of_neg (show x-y<0 by omega)];ring
  have hp' : v^2< |x| * |y| := by rw [←abs_mul,abs_of_neg hn];omega
  exact same_sign hv hp' (by rw [eq];exact abs_pos.mpr (sub_ne_zero.mpr (by
    rintro rfl; nlinarith only [hn,sq_nonneg x]))) (eq.trans_lt hl)

theorem Size.compare (h : Size C v x) (g : Size C v y) (hc : 0<C) : x<C^2*y := by
  calc
    x < C*v := h.small
    _ < C*(C*y) := mul_lt_mul_of_pos_left g.big hc
    _ = C^2*y := by ring

def scale (a X W : ℤ) :=
  2*(D a+1)*S a X W+2* |slope a X W| +1

variable {a X W u : ℤ}

theorem scale_pos (ha : a≤ -4) (hs : 0<S a X W) : 0<scale a X W := by
  have dp := (radicand ha).1
  unfold scale
  positivity

theorem sizes (ha : a≤ -4) (hs : 0<S a X W) (hq : V a X W<0)
    (hu : u^2-D a*v^2=1) (hv : |K a X W| < v) (hsu : v<u) :
    let s := S a (Ux a X W u v) (Uw a X W u v)
    let t := S a (Ux a X W u (-v)) (Uw a X W u (-v))
    let k := K a (Ux a X W u v) (Uw a X W u v)
    let l := K a (Ux a X W u (-v)) (Uw a X W u (-v))
    let G := scale a X W
    (Size G v s ∧ Size G v t) ∧ (Size G v |k| ∧ Size G v |l|) ∧ k*l<0 := by
  intro s t k l G
  have dp := (radicand ha).1
  have vp := lt_of_le_of_lt (abs_nonneg _) hv
  have up := vp.trans hsu
  have huc : u≤(D a+1)*v := by
    by_contra! hu'
    have h1 : 0<(D a+1)*v := by positivity
    have h2 := pow_lt_pow_left₀ hu' h1.le (by decide : 2≠0)
    nlinarith only [hu,h2,sq_nonneg (D a*v),mul_pos dp (sq_pos_of_pos vp),
      show 1≤v^2 by nlinarith]
  have hp : v^2<s*t := by
    unfold s t
    rw [first_product hu]
    have hn : V a (b a) (-B a)*V a X W<0 :=
      mul_neg_of_pos_of_neg (signs ha).2.1 hq
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v)
      (show V a (b a) (-B a)*V a X W+1≤0 by omega),sq_nonneg (S a X W),sq_pos_of_pos vp]
  have hk : k*l< -(v^2) := by
    unfold k l
    rw [second_product hu]
    have hn : 0<V a (a^2+3) (4*a)*V a X W := mul_pos_of_neg_of_neg (signs ha).1 hq
    have h2 := pow_lt_pow_left₀ hv (abs_nonneg _) (by decide : 2≠0)
    rw [sq_abs] at h2
    nlinarith only [h2,mul_nonneg (sq_nonneg v)
      (show 0≤V a (a^2+3) (4*a)*V a X W-1 by omega),sq_nonneg v]
  refine ⟨same_sign vp hp ?_ ?_,opp_sign vp hk ?_,hk.trans_le (neg_nonpos.mpr (sq_nonneg v))⟩
  · unfold s t
    rw [first_sum]
    positivity
  · unfold s t G scale
    rw [first_sum]
    nlinarith only [vp,mul_nonneg (abs_nonneg (slope a X W)) vp.le,
      mul_le_mul_of_nonneg_right huc hs.le]
  · unfold k l G scale
    rw [second_diff,abs_mul,abs_of_pos (show 0<2*v by positivity)]
    nlinarith only [vp,show 0<(D a+1)*S a X W*v by positivity]

#print axioms sizes
end ThreeCubesResearch.GUFlex.Moving
