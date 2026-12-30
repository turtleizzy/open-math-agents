import Mathlib

/-! Normalizing a triple tie and selecting the shifts for the residue test. -/
namespace ThreeCubesResearch.IX.Tie

/-- L and M stand for lW and mW. Only their sum and their two lower
bounds are needed. The central scalar order is K. -/
structure Region (l m a b W L M c d p q U V S T K r : ℝ) : Prop where
  sum : l+m = 1
  aeq : a = 1+l
  beq : b = 1+m
  pl : 2*p ≤ l
  qm : 2*q ≤ m
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  cost : L+M = W
  left : 2*l ≤ L
  right : 2*m ≤ M
  cl : 4*p ≤ c
  dr : 4*q ≤ d
  uc : U ≤ M-d
  vc : V ≤ L-c
  up : 0 ≤ U
  vp : 0 ≤ V
  sp : 0 ≤ S
  tp : 0 ≤ T
  kl : 2*L-c-b+q ≤ K
  kr : 2*M-d-a+p ≤ K
  sl : S = V+q-K
  tr : T = U+p-K
  width : r = U+V+p+q-K
  count : W+r-p-q ≤ 3*r-K

variable {l m a b W L M c d p q U V S T K r : ℝ}

set_option maxHeartbeats 700000 in
theorem region_bounds (h : Region l m a b W L M c d p q U V S T K r) :
    1/3 ≤ l ∧ 1/3 ≤ m ∧ 2 ≤ W ∧ 0 ≤ p+q ∧ p+q ≤ 1/2 ∧
    S+T = r-K ∧ r-K ≤ 3-W ∧ 2*r ≤ 3-3*(p+q) ∧
    3/4-(p+q)/4 ≤ r ∧ r+K-p-q ≤ W-4*(p+q) ∧
    a-p > r-K ∧ b-q > r-K ∧
    2*(3+r+K-p-q) ≤ 3*(W+r-p-q) := by
  rcases h with ⟨h1,ha,hb,hp,hq,hp0,hq0,hw,hl,hm,hc,hd,hu,hv,hu0,hv0,hs0,ht0,hkl,hkr,hs,ht,hr,hn⟩
  have hS : S ≤ b-L := by linarith only [hs,hv,hkl]
  have hT : T ≤ a-M := by linarith only [ht,hu,hkr]
  have hsum : S+T = r-K := by linarith only [hs,ht,hr]
  have hl' : 1/3 ≤ l := by linarith only [hT,ht0,hm,ha,h1]
  have hm' : 1/3 ≤ m := by linarith only [hS,hs0,hl,hb,h1]
  have hw' : 2 ≤ W := by linarith only [h1,hw,hl,hm]
  have hst : r-K ≤ 3-W := by linarith only [hsum,hS,hT,hw,ha,hb,h1]
  have hb' : r+K-p-q ≤ W-4*(p+q) := by linarith only [hr,hu,hv,hc,hd,hw]
  exact ⟨hl',hm',hw',by linarith only [hp0,hq0],by linarith only [h1,hp,hq],
    hsum,hst,by linarith only [hst,hb',hp0,hq0],
    by linarith only [hn,hst,hw',hp0,hq0,hkl,hkr,hw,ha,hb,h1,hv,hu,hv0,hu0],
    hb',by linarith only [hst,hw',ha,hp,hl'],by linarith only [hst,hw',hb,hq,hm'],
    by linarith only [hn,hb',hw',hp0,hq0]⟩

/-- The lower and upper bounds permit a strict interval for p/e. -/
theorem prime_opening (h : Region l m a b W L M c d p q U V S T K r)
    (hgap : 2*(3+r+K-p-q) < 3*(W+r-p-q)) :
    ∃ y : ℝ, 0 < y ∧ r < y ∧ r-K < y ∧ a+r-p < 2*y ∧ b+r-q < 2*y ∧
      3+r+K-p-q < 3*y ∧ 2*y < W+r-p-q ∧ y < 3-(r-K)-p-q := by
  obtain ⟨hl,hm,hw,hz,hz',_,hst,hr,hr',hsum,_,_,_⟩ := region_bounds h
  have hp := h.pl
  have hq := h.qm
  have hab := h.sum
  have ha := h.aeq
  have hb := h.beq
  have hp' := h.p0
  have hq' := h.q0
  let lo := max r (max (r-K) (max ((a+r-p)/2) (max ((b+r-q)/2) ((3+r+K-p-q)/3))))
  let hi := min ((W+r-p-q)/2) (3-(r-K)-p-q)
  have hlt : lo < hi := by
    simp only [lo,hi,max_lt_iff,lt_min_iff]
    repeat' constructor
    all_goals linarith
  obtain ⟨y,h1,h2⟩ := exists_between hlt
  simp only [lo,max_lt_iff] at h1
  simp only [hi,lt_min_iff] at h2
  obtain ⟨h3,h4,h5,h6,h7⟩ := h1
  obtain ⟨h8,h9⟩ := h2
  exact ⟨y,by linarith only [h3,hr',hz'],h3,h4,by linarith only [h5],
    by linarith only [h6],by linarith only [h7],by linarith only [h8],h9⟩

set_option maxHeartbeats 700000 in
theorem boundary (h : Region l m a b W L M c d p q U V S T K r)
    (hgap : 3*(W+r-p-q) ≤ 2*(3+r+K-p-q)) :
    W = 2 ∧ p = 0 ∧ q = 0 ∧ c = 0 ∧ d = 0 ∧ U = 2*m ∧ V = 2*l ∧
    K = 2/3 ∧ r = 4/3 ∧ S = 2*l-2/3 ∧ T = 2*m-2/3 ∧
    7/15 ≤ l ∧ l ≤ 8/15 := by
  have hw' := (region_bounds h).2.2.1
  rcases h with ⟨h1,ha,hb,hp,hq,hp0,hq0,hw,hl,hm,hc,hd,hu,hv,_,_,_,_,hkl,hkr,hs,ht,hr,hn⟩
  have h2 : r+K-p-q ≤ W-c-d := by linarith only [hw,hr,hu,hv]
  have hw2 : W = 2 := by linarith only [h2,hn,hgap,hc,hd,hp0,hq0,hw']
  have hpq : p+q = 0 := by linarith only [h2,hn,hgap,hc,hd,hp0,hq0,hw2]
  have hp' : p = 0 := by linarith only [hpq,hp0,hq0]
  have hq' : q = 0 := by linarith only [hpq,hp0,hq0]
  have hc' : c = 0 := by linarith only [h2,hn,hgap,hc,hd,hp',hq',hw2]
  have hd' : d = 0 := by linarith only [h2,hn,hgap,hc,hd,hp',hq',hw2]
  have hk : K = 2/3 := by linarith only [h2,hn,hgap,hc',hd',hpq,hw2]
  have hr' : r = 4/3 := by linarith only [h2,hn,hgap,hc',hd',hpq,hw2]
  have hl' : L = 2*l := by linarith only [hw,hl,hm,hw2,h1]
  have hm' : M = 2*m := by linarith only [hw,hl,hm,hw2,h1]
  have hu' : U = 2*m := by
    linarith only [hr,hr',hk,hpq,hc',hd',h1,hl',hm',hu,hv]
  have hv' : V = 2*l := by linarith only [hu',hr,hr',hk,hpq,h1]
  exact ⟨hw2,hp',hq',hc',hd',hu',hv',hk,hr',
    by linarith only [hs,hv',hq',hk],by linarith only [ht,hu',hp',hk],
    by linarith only [hkr,hm',hd',ha,h1,hk,hp'],
    by linarith only [hkl,hl',hc',hb,h1,hk,hq']⟩

#print axioms region_bounds
#print axioms prime_opening
#print axioms boundary

end ThreeCubesResearch.IX.Tie
