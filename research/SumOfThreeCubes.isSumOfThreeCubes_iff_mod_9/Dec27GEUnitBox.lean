import Dec27GEUnitBalance

/-! Bounds on all three embeddings and extraction of a linear element. -/
namespace ThreeCubesResearch.Dec27GE.Units

variable {a b K : ℤ} {p q r H m X Y Z : ℝ}

theorem backward (h : Frame (a:ℝ) b K p q r) (st : State p q r m X Y) :
    (∃ U V, State p q r m U V ∧ (1-(a:ℝ)*p)*U=X ∧ (1-(a:ℝ)*q)*V=Y) ∧
    (∃ U V, State p q r m U V ∧ (1+(b:ℝ)*p)*U=X ∧ (1+(b:ℝ)*q)*V=Y) := by
  constructor
  · refine back h (eps h).1 (1-K*a^3) (a-K*a^3*b) (a^2) ?_ ?_ ?_ st
    · push_cast; exact inv_first _ _ _ _ h.hp
    · push_cast; exact inv_first _ _ _ _ h.hq
    · push_cast; exact inv_first _ _ _ _ h.hr
  · refine back h (eps h).2 (1+K*b^3) (-b-K*b^3*a) (b^2) ?_ ?_ ?_ st
    · push_cast; exact inv_second _ _ _ _ h.hp
    · push_cast; exact inv_second _ _ _ _ h.hq
    · push_cast; exact inv_second _ _ _ _ h.hr

theorem bounded (h : Frame (a:ℝ) b K p q r)
    (hH : 0<H) (hm : m≠0) (st : State p q r m X Y) :
    ∃ U V W, Img p q r U V W ∧ U*V*W=m ∧
      |U|≤H ∧ |V|≤H ∧ H*|1+(b:ℝ)*p| < |U| ∧ H*|1-(a:ℝ)*q| < |V| := by
  let S := State p q r m
  have lo := descend S hH (fun _ _ ht => shrink h ht) st
  obtain ⟨U,V,ss,hu,hv,top⟩ := near_max S lo (fun _ _ ht => State.pos ht hm)
  obtain ⟨ba,bb⟩ := backward h ss
  have hg : 2≤|1-(a:ℝ)*r| := le_trans (by nlinarith [h.ha,h.big]) (neg_le_abs _)
  have hg' : 2≤|1+(b:ℝ)*r| := le_trans (by nlinarith [h.hb,h.big]) (le_abs_self _)
  have d := push S hg (eps h).1 top ba
  have e := push S hg' (eps h).2 top bb
  obtain ⟨W,hi,hw⟩ := ss
  refine ⟨U,V,W,hi,hw,hu,hv,e.resolve_right ?_,d.resolve_left ?_⟩
  · have hl : 1≤|1+(b:ℝ)*q| := le_trans (by nlinarith [h.hb,h.pos]) (le_abs_self _)
    exact not_lt_of_ge (hv.trans (le_mul_of_one_le_right hH.le hl))
  · have hl : 1≤|1-(a:ℝ)*p| := le_trans (by nlinarith [h.ha,h.neg]) (le_abs_self _)
    exact not_lt_of_ge (hu.trans (le_mul_of_one_le_right hH.le hl))

variable {c d k : ℝ}

theorem unitprod (h : Frame c d k p q r) :
    |1+d*p| * |1-c*q| * ((1-c*p)*(1+d*q)*r^3)=k := by
  have hp : 0<1+d*p := by linarith [h.ph]
  have hq : 1-c*q<0 := by linarith [h.ql]
  have hr : r^3= -k*(1-c*r)*(1+d*r) := by
    have e := h.hr
    unfold f at e
    linear_combination e
  rw [abs_of_pos hp,abs_of_neg hq,hr]
  have e := eps h
  linear_combination k*((1+d*p)*(1+d*q)*(1+d*r))*e.1+k*e.2

noncomputable def Ht (a b K : ℝ) := K*(a+b)/6

theorem third_bound (h : Frame c d k p q r) (hH : H=Ht c d k)
    (hm : 256*|m|≤k^2) (hn : X*Y*Z=m)
    (hx : H*|1+d*p| < |X|) (hy : H*|1-c*q| < |Y|) :
    3*|Z| < (r-p)*(r-q) := by
  have hc := h.ha
  have hd := h.hb
  have hk := h.hk
  have hr := h.big
  have hp := h.neg
  have hq := h.pos
  have pr : 0<r-p := by linarith
  have qr : 0<r-q := by
    have hj : 0<4/5*k*c*d := by positivity
    exact hj.trans_le h.rl
  have h₁ : 0≤1-c*p := by nlinarith
  have h₂ : 0≤1+d*q := by nlinarith
  have hz : 0<H := by rw [hH]; unfold Ht; positivity
  let R := (r-p)*(r-q)
  have hpR : 0<R := mul_pos pr qr
  have b₁ : H^2*k*|Z| ≤ |m| *((1-c*p)*(1+d*q)*r^3) := by
    rw [←hn,abs_mul,abs_mul]
    have hprod := mul_le_mul hx.le hy.le (by positivity) (abs_nonneg _)
    have hh := mul_le_mul_of_nonneg_right hprod
      (show 0≤|Z| * ((1-c*p)*(1+d*q)*r^3) by positivity)
    linarith [congrArg (fun t => H^2*t*|Z|) (unitprod h)]
  have b₂ := b₁.trans (mul_le_mul_of_nonneg_left (cross h) (abs_nonneg _))
  have z₁ := mul_le_mul_of_nonneg_right hm
    (show 0≤k*(c+d)^2*((r-p)*(r-q)) by positivity)
  have z₂ : 0<k^3*(c+d)^2*((r-p)*(r-q)) := by positivity
  apply lt_of_mul_lt_mul_left _ (show 0≤H^2*k by positivity)
  rw [hH] at b₂ ⊢
  unfold Ht at b₂ ⊢
  linarith only [b₂,z₁,z₂]

theorem lagrange (p q r x y z : ℝ) :
    (q-p)*(r-p)*(r-q)*z =
      A p x y z*(r-q) - A q x y z*(r-p) + A r x y z*(q-p) := by
  unfold A
  ring

theorem extract (h : Frame c d k p q r) (x y z : ℤ)
    (hx : |A p x y z|≤Ht c d k)
    (hy : |A q x y z|≤Ht c d k)
    (hz : 3*|A r x y z| < (r-p)*(r-q)) : z=0 := by
  have pos : 0<r-q := by
    have hc := h.ha
    have hd := h.hb
    have hk := h.hk
    have hj : 0<4/5*k*c*d := by positivity
    exact hj.trans_le h.rl
  have pq : 0<q-p := sub_pos.mpr (h.neg.trans h.pos)
  have pr : 0<r-p := by linarith
  have lo : 3*Ht c d k < (q-p)*(r-q) := sep h
  have lo' : 3*Ht c d k < (q-p)*(r-p) := by
    linarith [mul_le_mul_of_nonneg_left (show r-q≤r-p by linarith) pq.le]
  have h₁ := mul_lt_mul_of_pos_right
    (show 3*|A p x y z| < (q-p)*(r-p) by linarith) pos
  have h₂ := mul_lt_mul_of_pos_right
    (show 3*|A q x y z| < (q-p)*(r-q) by linarith) pr
  have h₃ := mul_lt_mul_of_pos_right hz pq
  have h₄ := (abs_add_le (A p x y z*(r-q)-A q x y z*(r-p))
    (A r x y z*(q-p))).trans (add_le_add (abs_sub _ _) (le_refl _))
  rw [←lagrange,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_pos pos,abs_of_pos pq,abs_of_pos pr] at h₄
  have hsmall : |(z:ℝ)|<1 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤(q-p)*(r-p)*(r-q) by positivity)
    linarith only [h₁,h₂,h₃,h₄]
  have hsmall' : |z|<1 := by exact_mod_cast hsmall
  rw [abs_lt] at hsmall'
  omega

end ThreeCubesResearch.Dec27GE.Units
#print axioms ThreeCubesResearch.Dec27GE.Units.backward
#print axioms ThreeCubesResearch.Dec27GE.Units.bounded
#print axioms ThreeCubesResearch.Dec27GE.Units.unitprod
#print axioms ThreeCubesResearch.Dec27GE.Units.third_bound
#print axioms ThreeCubesResearch.Dec27GE.Units.lagrange
#print axioms ThreeCubesResearch.Dec27GE.Units.extract
