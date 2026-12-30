import Mathlib

/-! A variable outer gap in the exceptional rational direction estimates. -/
namespace ThreeCubesResearch.IX.Wide

variable {a b l m i c d h β ρ M N K s t u v w r q n y W L B I : ℝ}

/-- Before normalizing by the cubic multiplicity e. The hypotheses use frame 1
and the sharp version of the scalar price bound, before dropping ρ. -/
theorem finite_width {e α ω : ℝ}
    (hw : 0 ≤ W) (hl : l ≤ m) (hi : 1 ≤ i)
    (hh : i ≤ h) (hd : 0 ≤ d) (he : e=l+m) (hb : b=e+m+1)
    (hc : (2*i+ω)*W ≤ c) (hm : 2*m*W-d+(m-l)+h ≤ N)
    (hn : N < (l+1/2)*W-c+(ω+1)*W+α)
    (hp : α+ρ < (m+1/2)*W-d+b-1/2)
    (hr : (e-m/2-3/2+3*i/2)*W+d/2-(b-1/2)/2 < ρ) :
    3*e*W < 9*e-1 := by
  rw [he] at hb hr ⊢
  linarith only [hi,hh,hl,hd,hb,hc,hm,hn,hp,hr,
    mul_nonneg (sub_nonneg.mpr hi) hw,mul_nonneg (sub_nonneg.mpr hl) hw]

/-- Normalized estimates in the variable-width case. L, B, I are lW, mW, iW. -/
structure Angular (a b l m i c d h β M N K W L B I : ℝ) : Prop where
  sum : l+m=1
  ord : l ≤ m
  left : a=1+l
  right : b=1+m
  slope : 0 ≤ i
  bend : i ≤ h
  leftLoss : 2*I ≤ c
  rightLoss : 0 ≤ d
  leftWidth : 2*l ≤ L
  rightWidth : 2*m ≤ B
  swing : 2*i ≤ I
  width : 2 ≤ W
  add : W=L+B
  price : W-B/2+3*I/2+d/2-b/2 ≤ β
  extreme : 2*B-d ≤ M
  extreme' : 2*L-c ≤ N
  move : N=M+(m-l)+h
  center : K=N-b
  bound : N ≤ W+b-2*I-d-(W-B/2+3*I/2+d/2-b/2)
  budget : d ≤ B
  compare : L ≤ B

theorem angle (H : Angular a b l m i c d h β M N K W L B I) :
    2/7 ≤ l ∧ i ≤ 3/32 ∧ 0 ≤ 2*l ∧ m ≤ 5/7 ∧ d ≤ 3/2 := by
  rcases H with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem right_nonzero (H : Angular a b l m i c d h β M N K W L B I)
    (hμ : K ≤ L-c-β+(W-2)) : False := by
  rcases H with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  linarith

structure LeftZero (a b l m i c d h β M N K W L B I s t u v n : ℝ) : Prop
    extends Angular a b l m i c d h β M N K W L B I where
  sp : 0 ≤ s
  tp : 0 ≤ t
  up : 0 ≤ u
  sh : s ≤ B-d+i-K
  th : t ≤ B-d+i-K
  uh : u ≤ B-d
  root : W + min (s+u) (min (t+v-i) (K+s+t-i)) ≤ n

theorem caps (H : LeftZero a b l m i c d h β M N K W L B I s t u v n) :
    s ≤ a-B ∧ t ≤ a-B ∧ 1/3 ≤ l ∧ s+t ≤ 1 ∧
    s+t+i < a ∧ s+t < b ∧ b+i < 2 ∧ s+u < 2-2*i ∧ i-2 < K := by
  obtain ⟨_,hi,_,_,_⟩ := angle H.toAngular
  rcases H with ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The one- and two-product leading alternatives. -/
theorem triple (H : LeftZero a b l m i c d h β M N K W L B I s t u v n)
    (hA : s+u < t+v-i → s+u < K+s+t-i → n ≤ i+s+u)
    (hB : t+v-i < s+u → t+v-i < K+s+t-i → n ≤ t+v)
    (hZ : K+s+t-i < s+u → K+s+t-i < t+v-i → n ≤ s+t)
    (hAB : s+u = t+v-i → s+u < K+s+t-i → n ≤ i+s+u+t+v)
    (hAZ : s+u = K+s+t-i → s+u < t+v-i → n ≤ a+s+u)
    (hBZ : t+v-i = K+s+t-i → t+v-i < s+u → n ≤ b+t+v) :
    u=t+K-i ∧ v=s+K := by
  obtain ⟨_,hi,_,_,_⟩ := angle H.toAngular
  obtain ⟨_,_,_,_,_,_,hb,hu,hk⟩ := caps H
  have ha : a < 2 := by linarith only [H.left,H.sum,H.ord]
  have hn := H.root
  rcases lt_trichotomy (s+u) (t+v-i) with h|h|h
  · rcases lt_trichotomy (s+u) (K+s+t-i) with h'|h'|h'
    · rw [min_eq_left (le_min h.le h'.le)] at hn
      linarith only [hn,hA h h',hi,H.width]
    · rw [min_eq_left (le_min h.le h'.le)] at hn
      linarith only [hn,hAZ h' h,ha,H.width]
    rw [min_eq_right (h'.trans h).le,min_eq_right h'.le] at hn
    linarith only [hn,hZ h' (h'.trans h),hk,H.width]
  · rcases lt_trichotomy (s+u) (K+s+t-i) with h'|h'|h'
    · rw [min_eq_left (le_min h.le h'.le)] at hn
      linarith only [hn,hAB h h',hu,h,H.width]
    · exact ⟨by linarith only [h,h'],by linarith only [h,h']⟩
    have hh : K+s+t-i < t+v-i := by linarith
    rw [min_eq_right hh.le,min_eq_right h'.le] at hn
    linarith only [hn,hZ h' hh,hk,H.width]
  · rcases lt_trichotomy (t+v-i) (K+s+t-i) with h'|h'|h'
    · rw [min_eq_left h'.le,min_eq_right h.le] at hn
      linarith only [hn,hB h h',hi,H.width]
    · rw [min_eq_left h'.le,min_eq_right h.le] at hn
      linarith only [hn,hBZ h' h,hb,H.width]
    rw [min_eq_right h'.le,min_eq_right (h'.trans h).le] at hn
    linarith only [hn,hZ (h'.trans h) h',hk,H.width]


/-- Rational multiplicity at an internal zero pays for the overlap. -/
theorem overlap (H : LeftZero a b l m i c d h β M N K W L B I s t u v n)
    (hu : u=t+K-i) (hv : v=s+K)
    (hw : w=s+t) (hr : r=K+w)
    (hsp : n ≤ 2*r+w)
    (h1 : v ≤ L-c+q) (h2 : u+i ≤ L-c+q) :
    v < n ∧ K-w+i ≤ q ∧ r+i < 2 := by
  obtain ⟨_,hi,_,_,_⟩ := angle H.toAngular
  obtain ⟨hs,ht,_,_,_,_,_,_,_⟩ := caps H
  have hh : W+r-i ≤ n := by
    have h := H.root
    rw [min_eq_left (by linarith only [hv] : t+v-i ≤ K+s+t-i),
      min_eq_left (by linarith only [hu,hv] : s+u ≤ t+v-i)] at h
    linarith only [h,hr,hw,hu]
  have h3 : K+w/2 ≤ B-d+i := by linarith only [H.sh,H.th,hw]
  have h4 : L+d-2*i ≤ 3*w/2 := by linarith only [h3,hh,hsp,hr,H.add]
  exact ⟨by linarith only [hh,hw,hr,hv,H.tp,hi,H.width],
    by linarith only [h1,h2,hu,hv,hw,h4,H.leftLoss,H.rightLoss,H.slope,H.swing],
    by linarith only [hr,h3,hw,hs,ht,H.sum,H.ord,H.left,H.rightLoss,hi]⟩

theorem bands (H : LeftZero a b l m i c d h β M N K W L B I s t u v n)
    (hu : u=t+K-i) (hv : v=s+K)
    (hw : w=s+t) (hr : r=K+w)
    (hsp : n ≤ 2*r+w)
    (h1 : v ≤ L-c+q) (h2 : u+i ≤ L-c+q)
    (hq : 0 < q) (hy : 2*y=W+r-i) :
    2*y ≤ n ∧
    max (a+u-y) t - min (a-i-s-y) (-s) < y ∧
    max (-b+t+y) t - min (-b-v+y) (-s) < y ∧
    max (a+u-y) (-b+t+y) - min (a-i-s-y) (-b-v+y) < y+q := by
  obtain ⟨_,hi,_,_,_⟩ := angle H.toAngular
  obtain ⟨hs,ht,_,_,ha',hb',hb,_,_⟩ := caps H
  obtain ⟨_,hd,hr'⟩ := overlap H hu hv hw hr hsp h1 h2
  have ha : a < 2 := by linarith only [H.left,H.sum,H.ord]
  have hab : a+b=3 := by linarith only [H.left,H.right,H.sum]
  have hn := H.root
  rw [min_eq_left (by linarith only [hv] : t+v-i ≤ K+s+t-i),
    min_eq_left (by linarith only [hu,hv] : s+u ≤ t+v-i)] at hn
  have hw' : w < y := by linarith only [hr,hy,hw,H.up,hu,ht,hs,H.ord,H.sum,H.width,H.left,H.rightWidth]
  have hwid := H.width
  have hs' : w ≤ 3-W := by
    have h := H.compare
    linarith only [h,hs,ht,H.left,H.ord,H.sum,hw,H.add]
  refine ⟨by linarith only [hn,hy,hr,hw,hu],?_,?_,?_⟩ <;>
    simp only [sub_lt_iff_lt_add, add_min, lt_min_iff, max_lt_iff] <;>
    constructor <;> constructor <;> linarith

#print axioms finite_width
#print axioms angle
#print axioms right_nonzero
#print axioms caps
#print axioms triple
#print axioms overlap
#print axioms bands

end ThreeCubesResearch.IX.Wide
