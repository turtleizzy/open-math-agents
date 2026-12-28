import Dec27GEUnitForm
import Mathlib.Tactic.FieldSimp

/-! Three separated real embeddings and bounds for the unit action. -/
namespace ThreeCubesResearch.Dec27GE.Units
variable {a b K p q r : ℝ}

structure Frame (a b K p q r : ℝ) : Prop extends Roots a b K p q r where
  ha : 1≤a
  hb : 1≤b
  hk : 16≤K
  hp : f a b K p=0
  hq : f a b K q=0
  hr : f a b K r=0
  neg : p<0
  pos : 0<q
  pl : 3/4≤ -b*p
  ph : -b*p<1
  ql : 1<a*q
  qh : a*q≤5/4
  rl : 4/5*K*a*b≤r-q
  rh : r≤6/5*K*a*b
  big : 4≤r

theorem short_neg (ha : 1≤a) (hb : 1≤b) (hk : 16≤K) :
    ∃ p : ℝ, f a b K p=0 ∧ p<0 ∧ 3/4≤ -b*p ∧ -b*p<1 := by
  let G (t : ℝ) := K*b^2*(1-t)*(b+a*t)-t^3
  have bc : 0<b := by linarith
  have klo : 16≤K*b^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1≤b^2 by nlinarith) (show 0≤K by linarith)]
  have gc : Continuous G := by unfold G; fun_prop
  have gl : 0≤G (3/4) := by
    unfold G
    linarith [mul_le_mul_of_nonneg_left (show 1≤b+a*(3/4) by linarith)
      (show 0≤K*b^2 by linarith)]
  have gu : G 1<0 := by norm_num [G]
  obtain ⟨x,⟨h₁,h₂⟩,hx⟩ := intermediate_value_Icc' (show (3/4:ℝ)≤1 by norm_num)
    gc.continuousOn (show (0:ℝ)∈Set.Icc (G 1) (G (3/4)) from ⟨gu.le,gl⟩)
  have he : -b*(-x/b)=x := by field_simp
  refine ⟨-x/b,?_, div_neg_of_neg_of_pos (by linarith) bc, ?_, ?_⟩
  · dsimp only [f]
    field_simp
    dsimp only [G] at hx
    linear_combination hx
  · rwa [he]
  · rw [he]
    exact lt_of_le_of_ne h₂ (by intro e; rw [e] at hx; exact gu.ne hx)

theorem short_pos (ha : 1≤a) (hb : 1≤b) (hk : 16≤K) :
    ∃ q : ℝ, f a b K q=0 ∧ 0<q ∧ 1<a*q ∧ a*q≤5/4 := by
  let G (t : ℝ) := t^3+K*a^2*(1-t)*(a+b*t)
  have ac : 0<a := by linarith
  have klo : 16≤K*a^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1≤a^2 by nlinarith) (show 0≤K by linarith)]
  have gc : Continuous G := by unfold G; fun_prop
  have gl : G (5/4)≤0 := by
    unfold G
    linarith [mul_le_mul_of_nonneg_left (show 1≤a+b*(5/4) by linarith)
      (show 0≤K*a^2 by linarith)]
  have gu : 0<G 1 := by norm_num [G]
  obtain ⟨x,⟨h₁,h₂⟩,hx⟩ := intermediate_value_Icc' (show (1:ℝ)≤5/4 by norm_num)
    gc.continuousOn (show (0:ℝ)∈Set.Icc (G (5/4)) (G 1) from ⟨gl,gu.le⟩)
  have he : a*(x/a)=x := by field_simp
  refine ⟨x/a,?_, div_pos (by linarith) ac, ?_, ?_⟩
  · dsimp only [f]
    field_simp
    dsimp only [G] at hx
    linear_combination hx
  · rw [he]
    exact lt_of_le_of_ne h₁ (by intro e; rw [←e] at hx; exact gu.ne' hx)
  · rwa [he]

theorem frame (ha : 1≤a) (hb : 1≤b) (hk : 16≤K) :
    ∃ p q r : ℝ, Frame a b K p q r := by
  obtain ⟨p,hp,pp,pl,ph⟩ := short_neg ha hb hk
  obtain ⟨q,hq,qp,ql,qh⟩ := short_pos ha hb hk
  let r := K*a*b-p-q
  have hr := from_roots hp hq (pp.trans qp).ne (rfl : r=K*a*b-p-q)
  have ka : 16≤K*a := by nlinarith
  have kab : 16≤K*a*b := by nlinarith
  have pup : -1<p := by nlinarith
  have qup : q≤5/4 := by nlinarith
  exact ⟨p,q,r,hr,ha,hb,hk,hp,hq,third hr,pp,qp,pl,ph,ql,qh,
    by unfold r; linarith,by unfold r; linarith,by unfold r; linarith⟩

theorem eps (h : Frame a b K p q r) :
    (1-a*p)*(1-a*q)*(1-a*r)=1 ∧ (1+b*p)*(1+b*q)*(1+b*r)=1 := by
  have e := product h.toRoots 1 (-a) 0
  have d := product h.toRoots 1 b 0
  rw [first_unit] at e
  rw [second_unit] at d
  unfold A at e d
  constructor
  · linear_combination -e
  · linear_combination -d

theorem cross (h : Frame a b K p q r) :
    (1-a*p)*(1+b*q)*r^3 ≤ (9/4)*K*(a+b)^2*((r-p)*(r-q)) := by
  have ha := h.ha
  have hb := h.hb
  have hk := h.hk
  have hp := h.neg
  have hq := h.pos
  have hr := h.big
  have e : (1-a*p)*b≤a+b := by
    linarith [mul_le_mul_of_nonneg_left h.ph.le (show 0≤a by linarith)]
  have d : (1+b*q)*a≤5/4*(a+b) := by
    linarith [mul_le_mul_of_nonneg_left h.qh (show 0≤b by linarith)]
  have u : 0≤1-a*p := by nlinarith
  have v : 0≤1+b*q := by nlinarith
  have ed := mul_le_mul e d (by positivity) (by linarith)
  have edr : (1-a*p)*(1+b*q)*r≤(3/2)*K*(a+b)^2 := by
    have w := mul_le_mul_of_nonneg_left h.rh (mul_nonneg u v)
    linarith [mul_le_mul_of_nonneg_left ed (show 0≤K by linarith)]
  have e₁ : r≤r-p := by linarith
  have e₂ : r≤3/2*(r-q) := by linarith [h.rh,h.rl]
  have e₃ := mul_le_mul e₁ e₂ (by linarith) (by linarith)
  have e₄ := mul_le_mul edr e₃ (by positivity) (by positivity)
  linarith

theorem sep (h : Frame a b K p q r) :
    3*(K*(a+b)/6)<(q-p)*(r-q) := by
  have ha := h.ha
  have hb := h.hb
  have hk := h.hk
  have eq : 3/4*(a+b)≤(q-p)*a*b := by
    linarith [mul_le_mul_of_nonneg_left h.ql.le (show 0≤b by linarith),
      mul_le_mul_of_nonneg_left h.pl (show 0≤a by linarith)]
  have k₁ : 0<K*(a+b) := by positivity
  linarith [mul_le_mul_of_nonneg_left eq (show 0≤K by linarith),
    mul_le_mul_of_nonneg_left h.rl (sub_nonneg.mpr (h.neg.le.trans h.pos.le))]

end ThreeCubesResearch.Dec27GE.Units

#print axioms ThreeCubesResearch.Dec27GE.Units.short_neg
#print axioms ThreeCubesResearch.Dec27GE.Units.short_pos
#print axioms ThreeCubesResearch.Dec27GE.Units.frame
#print axioms ThreeCubesResearch.Dec27GE.Units.eps
#print axioms ThreeCubesResearch.Dec27GE.Units.cross
#print axioms ThreeCubesResearch.Dec27GE.Units.sep
