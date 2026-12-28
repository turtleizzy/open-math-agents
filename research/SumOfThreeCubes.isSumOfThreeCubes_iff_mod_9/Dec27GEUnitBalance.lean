import Dec27GEUnitRoots

/-! Elementary two-coordinate balancing. The estimate only uses a point
within a factor two of the supremum of an absolute product. -/
namespace ThreeCubesResearch.Dec27GE.Units
variable {p q r m X Y Z H : ℝ}

def State (p q r m X Y : ℝ) : Prop :=
   ∃ Z, Img p q r X Y Z ∧ X*Y*Z=m

theorem descend (S : ℝ → ℝ → Prop) (hH : 0<H)
    (shrink : ∀ x y, S x y → ∃ u v, S u v ∧ 2*(|u|+|v|)≤|x|+|y|)
    (st : S X Y) :
    ∃ u v, S u v ∧ |u|≤H ∧ |v|≤H := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((|X|+|Y|)/H)
  replace hn := ((div_lt_iff₀ hH).mp hn).le
  induction n generalizing X Y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    exact ⟨X,Y,st,by linarith [abs_nonneg Y],by linarith [abs_nonneg X]⟩
  | succ n ih =>
    by_cases h : |X|+|Y|≤H
    · exact ⟨X,Y,st,by linarith [abs_nonneg Y],by linarith [abs_nonneg X]⟩
    obtain ⟨u,v,s,c⟩ := shrink X Y st
    rw [Nat.cast_succ] at hn
    by_cases hz : n=0
    · rw [hz] at hn
      norm_num at hn
      exact (h hn).elim
    have hl : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    exact ih s (by linarith [le_mul_of_one_le_left hH.le hl])

theorem near_max (S : ℝ → ℝ → Prop) (h : ∃ x y, S x y ∧ |x|≤H ∧ |y|≤H)
    (pos : ∀ x y, S x y → 0 < |x| * |y|) :
    ∃ x y, S x y ∧ |x|≤H ∧ |y|≤H ∧
      ∀ u v, S u v → |u|≤H → |v|≤H → |u| * |v|<2*(|x| * |y|) := by
  let V := {t : ℝ | ∃ x y, S x y ∧ |x|≤H ∧ |y|≤H ∧ t=|x| * |y|}
  have bd : BddAbove V := by
    refine ⟨H*H,?_⟩
    rintro _ ⟨x,y,_,hx,hy,rfl⟩
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  obtain ⟨x,y,s,hx,hy⟩ := h
  have zv : |x| * |y|∈V := ⟨x,y,s,hx,hy,rfl⟩
  have hp := (pos x y s).trans_le (le_csSup bd zv)
  obtain ⟨t,⟨a,b,w,ha,hb,rfl⟩,ht⟩ :=
    exists_lt_of_lt_csSup (show V.Nonempty from ⟨_,zv⟩)
      (show sSup V/2<sSup V by linarith)
  refine ⟨a,b,w,ha,hb,?_⟩
  intro u v st hu hv
  have hv' : |u| * |v|∈V := ⟨u,v,st,hu,hv,rfl⟩
  exact lt_of_le_of_lt (le_csSup bd hv') (by linarith)

theorem push (S : ℝ → ℝ → Prop) {e f g : ℝ} (hg : 2≤|g|) (he : e*f*g=1)
    (better : ∀ u v, S u v → |u|≤H → |v|≤H → |u| * |v|<2*(|X| * |Y|))
    (back : ∃ u v, S u v ∧ e*u=X ∧ f*v=Y) :
    H*|e| < |X| ∨ H*|f| < |Y| := by
  by_contra! bad
  obtain ⟨u,v,st,hu,hv⟩ := back
  have e0 : e≠0 := by rintro rfl; simp at he
  have f0 : f≠0 := by rintro rfl; simp at he
  have leu : |u|≤H := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr e0)
    rw [←abs_mul,hu,mul_comm]
    exact bad.1
  have lev : |v|≤H := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr f0)
    rw [←abs_mul,hv,mul_comm]
    exact bad.2
  have hprod : |u| * |v|=|X| * |Y| * |g| := by
    rw [←abs_mul,←abs_mul,←abs_mul]
    congr 1
    rw [←hu,←hv]
    linear_combination -u*v*he
  have h := better u v st leu lev
  rw [hprod] at h
  linarith [mul_le_mul_of_nonneg_left hg (mul_nonneg (abs_nonneg X) (abs_nonneg Y))]

variable {a b K : ℤ}
theorem State.pos (st : State p q r m X Y) (hm : m≠0) : 0 < |X| * |Y| := by
  obtain ⟨Z,_,hv⟩ := st
  rw [←abs_mul]
  apply abs_pos.mpr
  intro h
  exact hm (by rw [←hv,h,zero_mul])

theorem back (h : Frame (a:ℝ) b K p q r) {e f g : ℝ}
    (he : e*f*g=1) (u v w : ℤ) (hu : e*A p u v w=1)
    (hv : f*A q u v w=1) (hw : g*A r u v w=1) (st : State p q r m X Y) :
    ∃ U V, State p q r m U V ∧ e*U=X ∧ f*V=Y := by
  obtain ⟨Z,hi,hz⟩ := st
  refine ⟨_,_,⟨_,hi.mul h.hp h.hq h.hr u v w,?_⟩,?_,?_⟩
  · have h₁ : (e*A p u v w)*(f*A q u v w)*(g*A r u v w)=1 := by
      rw [hu,hv,hw]; ring
    have h₂ : A p u v w*A q u v w*A r u v w=1 := by
      linear_combination h₁-(A p u v w*A q u v w*A r u v w)*he
    rw [←hz]
    linear_combination X*Y*Z*h₂
  · rw [←mul_assoc,hu,one_mul]
  · rw [←mul_assoc,hv,one_mul]

theorem half {a b K t : ℝ} (ht : f a b K t=0) (hk : 16≤K) (h : |t|≤2) :
    2*|(1-a*t)*(1+b*t)|≤1 := by
  have e : K*((1-a*t)*(1+b*t))= -t^3 := by
    unfold f at ht
    linear_combination ht
  have e' := congrArg abs e
  rw [abs_mul,abs_of_pos (show 0<K by linarith),abs_neg,abs_pow] at e'
  linarith [pow_le_pow_left₀ (abs_nonneg t) h 3,
    mul_le_mul_of_nonneg_right hk (abs_nonneg ((1-a*t)*(1+b*t)))]

theorem shrink (h : Frame (a:ℝ) b K p q r) (st : State p q r m X Y) :
    ∃ U V, State p q r m U V ∧ 2*(|U|+|V|)≤|X|+|Y| := by
  let B (t : ℝ) := (1-(a:ℝ)*t)*(1+(b:ℝ)*t)
  have hh (t : ℝ) : A t 1 ((b-a:ℤ):ℝ) ((-a*b:ℤ):ℝ)=B t := by
    unfold A B
    push_cast
    ring
  obtain ⟨Z,hi,hz⟩ := st
  refine ⟨B p*X,B q*Y,⟨B r*Z,?_,?_⟩,?_⟩
  · have j := hi.mul h.hp h.hq h.hr 1 (b-a) (-a*b)
    simpa only [Int.cast_one,hh] using j
  · have e := eps h
    have e' : B p*B q*B r=1 := by
      unfold B
      linear_combination ((1+(b:ℝ)*p)*(1+b*q)*(1+b*r))*e.1+e.2
    rw [←hz]
    linear_combination X*Y*Z*e'
  · have hp : |p|≤2 := by
      rw [abs_of_neg h.neg]
      nlinarith [h.hb,h.ph,h.neg]
    have hq : |q|≤2 := by
      rw [abs_of_pos h.pos]
      nlinarith [h.ha,h.qh,h.pos]
    have e : 2*|B p|≤1 := half h.hp h.hk hp
    have d : 2*|B q|≤1 := half h.hq h.hk hq
    rw [abs_mul (B p) X,abs_mul (B q) Y]
    linarith [mul_le_mul_of_nonneg_right e (abs_nonneg X),
      mul_le_mul_of_nonneg_right d (abs_nonneg Y)]

end ThreeCubesResearch.Dec27GE.Units

#print axioms ThreeCubesResearch.Dec27GE.Units.descend
#print axioms ThreeCubesResearch.Dec27GE.Units.near_max
#print axioms ThreeCubesResearch.Dec27GE.Units.push
#print axioms ThreeCubesResearch.Dec27GE.Units.back
#print axioms ThreeCubesResearch.Dec27GE.Units.half
#print axioms ThreeCubesResearch.Dec27GE.Units.shrink
