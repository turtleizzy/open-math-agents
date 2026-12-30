import Mathlib

/-! Finite comparisons for a possible common rational direction at the internal gap. -/
namespace ThreeCubesResearch.IX.Zero

variable {a b l m i c d h β ρ M N K s t u v w r q n y : ℝ}

structure Angular (a b l m i c d h β M N K : ℝ) : Prop where
  sum : l+m=1
  ord : l ≤ m
  left : a=1+l
  right : b=1+m
  slope : 0 ≤ i
  bend : i ≤ h
  leftLoss : 4*i ≤ c
  rightLoss : 0 ≤ d
  price : 3*l/2+3*i+d/2 ≤ β
  extreme : 4*m-d ≤ M
  extreme' : 4*l-c ≤ N
  move : N=M+(m-l)+h
  center : K=N-b
  bound : N ≤ 2+b-4*i-d-(3*l/2+3*i+d/2)

theorem angle (H : Angular a b l m i c d h β M N K) :
    2/7 ≤ l ∧ i ≤ 3/32 ∧ 0 ≤ 2*l ∧ m ≤ 5/7 := by
  rcases H with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem right_nonzero (H : Angular a b l m i c d h β M N K)
    (hμ : K ≤ 2*l-c-β) : False := by
  rcases H with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  linarith

structure LeftZero (a b l m i c d h β M N K ρ s t u v n : ℝ) : Prop
    extends Angular a b l m i c d h β M N K where
  nonneg : 0 ≤ ρ
  sp : 0 ≤ s
  tp : 0 ≤ t
  up : 0 ≤ u
  sh : s ≤ 2*m-d+i-ρ-K
  th : t ≤ 2*m-d+i-ρ-K
  uh : u ≤ 2*m-d-ρ
  root : 2 + min (s+u) (min (t+v-i) (K+s+t-i)) ≤ n

theorem caps (H : LeftZero a b l m i c d h β M N K ρ s t u v n) :
    s ≤ 3*l-1-ρ ∧ t ≤ 3*l-1-ρ ∧ 1/3 ≤ l ∧ s+t ≤ 1 ∧
    s+t+i < a ∧ s+t < b ∧ b+i < 2 ∧ s+u < 2-2*i ∧ i-2 < K := by
  obtain ⟨_,hi,_,_⟩ := angle H.toAngular
  rcases H with ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The one- and two-product leading alternatives. -/
theorem triple (H : LeftZero a b l m i c d h β M N K ρ s t u v n)
    (hA : s+u < t+v-i → s+u < K+s+t-i → n ≤ i+s+u)
    (hB : t+v-i < s+u → t+v-i < K+s+t-i → n ≤ t+v)
    (hZ : K+s+t-i < s+u → K+s+t-i < t+v-i → n ≤ s+t)
    (hAB : s+u = t+v-i → s+u < K+s+t-i → n ≤ i+s+u+t+v)
    (hAZ : s+u = K+s+t-i → s+u < t+v-i → n ≤ a+s+u)
    (hBZ : t+v-i = K+s+t-i → t+v-i < s+u → n ≤ b+t+v) :
    u=t+K-i ∧ v=s+K := by
  obtain ⟨_,hi,_,_⟩ := angle H.toAngular
  obtain ⟨_,_,_,_,_,_,hb,hu,hk⟩ := caps H
  have ha : a < 2 := by linarith only [H.left,H.sum,H.ord]
  have hn := H.root
  rcases lt_trichotomy (s+u) (t+v-i) with h|h|h
  · rcases lt_trichotomy (s+u) (K+s+t-i) with h'|h'|h'
    · rw [min_eq_left (le_min h.le h'.le)] at hn
      linarith only [hn,hA h h',hi]
    · rw [min_eq_left (le_min h.le h'.le)] at hn
      linarith only [hn,hAZ h' h,ha]
    rw [min_eq_right (h'.trans h).le,min_eq_right h'.le] at hn
    linarith only [hn,hZ h' (h'.trans h),hk]
  · rcases lt_trichotomy (s+u) (K+s+t-i) with h'|h'|h'
    · rw [min_eq_left (le_min h.le h'.le)] at hn
      linarith only [hn,hAB h h',hu,h]
    · exact ⟨by linarith only [h,h'],by linarith only [h,h']⟩
    have hh : K+s+t-i < t+v-i := by linarith
    rw [min_eq_right hh.le,min_eq_right h'.le] at hn
    linarith only [hn,hZ h' hh,hk]
  · rcases lt_trichotomy (t+v-i) (K+s+t-i) with h'|h'|h'
    · rw [min_eq_left h'.le,min_eq_right h.le] at hn
      linarith only [hn,hB h h',hi]
    · rw [min_eq_left h'.le,min_eq_right h.le] at hn
      linarith only [hn,hBZ h' h,hb]
    rw [min_eq_right h'.le,min_eq_right (h'.trans h).le] at hn
    linarith only [hn,hZ (h'.trans h) h',hk]

#print axioms angle
#print axioms right_nonzero
#print axioms caps
#print axioms triple


/-- At a triple tie the rational multiplicity pays for the overlap. -/
theorem overlap (H : LeftZero a b l m i c d h β M N K ρ s t u v n)
    (hu : u=t+K-i) (hv : v=s+K)
    (hw : w=s+t) (hr : r=K+w)
    (hsp : n ≤ 2*r+w)
    (h1 : v ≤ 2*l-c+q) (h2 : u+i ≤ 2*l-c+q) :
    v < n ∧ K-w+i ≤ q ∧ r+i < 2 := by
  obtain ⟨_,hi,_,_⟩ := angle H.toAngular
  obtain ⟨hs,ht,_,_,_,_,_,_,_⟩ := caps H
  have hh : 2+r-i ≤ n := by
    have h := H.root
    rw [min_eq_left (by linarith only [hv] : t+v-i ≤ K+s+t-i),
      min_eq_left (by linarith only [hu,hv] : s+u ≤ t+v-i)] at h
    linarith only [h,hr,hw,hu]
  have h3 : K+w/2 ≤ 2*m-d+i := by linarith only [H.sh,H.th,H.nonneg,hw]
  have h4 : 2*l+d-2*i ≤ 3*w/2 := by linarith only [h3,hh,hsp,hr,H.sum]
  exact ⟨by linarith only [hh,hw,hr,hv,H.tp,hi],
    by linarith only [h1,h2,hu,hv,hw,h4,H.leftLoss,H.rightLoss,H.slope],
    by linarith only [hr,h3,hw,hs,ht,H.sum,H.ord,H.nonneg,H.rightLoss,hi]⟩

/-- The shifted supports have a common short interval in pairs with F.
The two outside supports together may exceed length y. -/
theorem bands (H : LeftZero a b l m i c d h β M N K ρ s t u v n)
    (hu : u=t+K-i) (hv : v=s+K)
    (hw : w=s+t) (hr : r=K+w)
    (hsp : n ≤ 2*r+w)
    (h1 : v ≤ 2*l-c+q) (h2 : u+i ≤ 2*l-c+q)
    (hq : 0 < q) (hy : 2*y=2+r-i) :
    2*y ≤ n ∧
    max (a+u-y) t - min (a-i-s-y) (-s) < y ∧
    max (-b+t+y) t - min (-b-v+y) (-s) < y ∧
    max (a+u-y) (-b+t+y) - min (a-i-s-y) (-b-v+y) < y+q := by
  obtain ⟨_,hi,_,_⟩ := angle H.toAngular
  obtain ⟨hs,ht,_,_,ha',hb',hb,_,_⟩ := caps H
  obtain ⟨_,hd,hr'⟩ := overlap H hu hv hw hr hsp h1 h2
  have ha : a < 2 := by linarith only [H.left,H.sum,H.ord]
  have hab : a+b=3 := by linarith only [H.left,H.right,H.sum]
  have hn := H.root
  rw [min_eq_left (by linarith only [hv] : t+v-i ≤ K+s+t-i),
    min_eq_left (by linarith only [hu,hv] : s+u ≤ t+v-i)] at hn
  have hw' : w < y := by linarith only [hr,hy,hw,H.up,hu,ht,hs,H.ord,H.sum,H.nonneg]
  refine ⟨by linarith only [hn,hy,hr,hw,hu],?_,?_,?_⟩ <;>
    simp only [sub_lt_iff_lt_add, add_min, lt_min_iff, max_lt_iff] <;>
    constructor <;> constructor <;> linarith

#print axioms overlap
#print axioms bands

end ThreeCubesResearch.IX.Zero
