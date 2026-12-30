import Dec30IXCrossGrid

/-! A fixed Pell conic and the positive units preserving residues. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 800000

/-- A point on the fixed first Pell conic with the two prescribed residues. -/
structure Frame (r q : ℤ) : Prop where
  pr : 0 < r
  pq : 0 < q
  eqn : q^2 - 202929*r^2 = -13678328
  rmod : r%6=3
  qmod : q%9=5

def index (r : ℤ) := 57*r^2-3842

def Good (v : ℤ) : Prop := 775 ≤ v ∧ v%18=1 ∧ Seed v

theorem frames (N : ℤ) : ∃ r q : ℤ, N < r ∧ Frame r q := by
  have h : Seed 3758 := ⟨by norm_num,3,185,start,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨m,k,w,hm,hm',hk⟩ := grow h |N| (abs_nonneg N)
  have h0 := abs_nonneg N
  have h1 := le_abs_self N
  refine ⟨3*m,9*k-4,by omega,by omega,by omega,?_,by omega,by omega⟩
  unfold W delta at w
  nlinarith only [w]

theorem Frame.good {r q : ℤ} (e : Frame r q) : Good (index r) := by
  obtain ⟨hr,hq,w,hr',hq'⟩ := e
  obtain ⟨m, em⟩ : ∃ m : ℤ, r = 3*m := ⟨r/3, by omega⟩
  obtain ⟨k, ek⟩ : ∃ k : ℤ, q = 9*k-4 := ⟨q/9+1, by omega⟩
  have hv : 775 ≤ index r := by
    have h8 : 8 < r := by nlinarith only [hr,w,sq_nonneg q]
    unfold index
    nlinarith only [show 9 ≤ r by omega]
  refine ⟨hv, ?_, by omega, m,k,?_,by omega,by omega,by omega⟩
  · obtain ⟨t,ht⟩ : ∃ t : ℤ, r = 6*t+3 := ⟨r/6, by omega⟩
    unfold index
    rw [ht]
    ring_nf
    omega
  · rw [show index r = other 3758 m by unfold index other; rw [em]; ring, exchange]
    unfold W delta
    rw [em,ek] at w
    nlinarith only [w]

/-- Moves used on the fixed conic, each with its own inverse. -/
structure Move where
  a : ℤ
  b : ℤ
  pa : 0 < a
  pb : 0 < b
  eqn : a^2 - 202929*b^2 = 1
  amod : a%9=1
  bmod : b%6=0

instance : Infinite Move := by
  constructor
  intro h
  obtain ⟨L,hL⟩ := (Set.finite_range Move.a).bddAbove
  obtain ⟨a,b,e,ha,hb,⟨i,hi⟩,⟨j,hj⟩⟩ := units 3758 |L| (by norm_num) (abs_nonneg L)
  have hl := le_abs_self L
  have hp := abs_nonneg L
  norm_num [delta] at e
  let u : Move := ⟨a,b,by omega,hb,e,by omega,by omega⟩
  exact (not_le.mpr (lt_of_le_of_lt hl ha)) (hL (Set.mem_range_self u))

theorem Move.by_b {u v : Move} (h : u.b = v.b) : u = v := by
  rcases u with ⟨a,b,ha,hb,hu,_,_⟩
  rcases v with ⟨c,d,hc,hd,hv,_,_⟩
  change b=d at h
  subst d
  have : a=c := by nlinarith
  subst c
  rfl

#print axioms frames
#print axioms Frame.good
#print axioms Move.by_b

end ThreeCubesResearch.IX.Cross
