import Dec27GEOrbitPeriod

/-! Permit a terminal pair (-1,-w) for every nonzero marked divisor w. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {s : State ℤ} {w H : ℤ} {j : ℕ}

private theorem terminal (ha : 0<s.a) (hb : 3*|w| +2<s.b) (dv : w∣1-s.a*s.b) :
    ∃ t : State ℤ, t.Strong ∧ t.a=s.a ∧ t.b=s.b ∧
      1< |t.x| ∧ t.y= -1 ∧ t.next.y= -w := by
  obtain ⟨x,hx⟩ := dv
  have h : s.a+1< |x| := by
    by_contra! le
    have k := mul_le_mul_of_nonneg_left le (abs_nonneg w)
    rw [←abs_mul,←hx] at k
    have m := neg_le_abs (1-s.a*s.b)
    nlinarith only [k,m,show 3*|w| +3 ≤ s.b by omega,show 1 ≤ s.a by omega,abs_nonneg w,
      mul_nonneg (show 0 ≤ s.b-3*|w| -3 by omega) (show 0 ≤ s.a-1 by omega),
      mul_nonneg (show 0 ≤ s.a-1 by omega) (abs_nonneg w)]
  have e : ∀ z : ℤ, IsCoprime (-1) z := fun _ => ⟨-1,0,by ring⟩
  refine ⟨⟨s.a,s.b,x,-1,w-s.b*x^2⟩,
    ⟨?_,(e _).symm,⟨w,1,?_⟩,e _,?_,Or.inr h⟩,rfl,rfl,?_,rfl,?_⟩
  · dsimp [Valid]
    linear_combination hx
  · dsimp
    linear_combination -hx
  · change |(-1:ℤ)| ≤ |x|
    norm_num
    omega
  · change 1< |x|
    omega
  · dsimp [next]
    ring

private theorem taller (ha : 0<s.a) (hb : 4 ≤ s.b) (i : ℕ) :
    0<(s.go i).a ∧ s.b≤(s.go i).b := by
  induction i with
  | zero => exact ⟨ha,le_rfl⟩
  | succ i ih =>
    have h := mul_pos ih.1 (show 0<(s.go i).b by omega)
    exact ⟨h,ih.2.trans (le_mul_of_one_le_left (by omega) (show 1≤(s.go i).a*(s.go i).b by omega))⟩

structure Finish (s r : State ℤ) (j : ℕ) (w H : ℤ) : Prop where
  strong : r.Strong
  a : r.a=s.a
  b : r.b=s.b
  neg : r.x<0
  lx : H< |r.x|
  ly : H< |r.y|
  lastA : (r.go j).a=(s.go j).a
  lastB : (r.go j).b=(s.go j).b
  lastX : (r.go j).x= -1
  lastY : (r.go j).y= -w

theorem pull_terminal (ha : 0<s.a) (hb : 4 ≤ s.b) (big : 3*|w| +2<s.b)
    (hj : H+2<(j:ℤ)) (j0 : 2≤j) (j3 : j%3=0) (dv : w∣1-(s.go j).a) :
    ∃ r : State ℤ, Finish s r j w H := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨pa,pb⟩ := taller ha hb j
    obtain ⟨t,ht,ta,tb,tx,ty,tw⟩ := terminal pa (big.trans_le pb) dv
    obtain ⟨r,hr,ra,rb,rt,lo,hi,_,path⟩ := pull_path ha hb j ht ta.symm tb.symm
    have hra : 0<r.a := ra ▸ ha
    have hrb : 4≤r.b := rb ▸ hb
    have f : t.x.sign=1 ∨ t.x.sign= -1 := by
      rcases (abs_pos.mp (show 0< |t.x| by omega)).lt_or_gt with h|h <;>
        simp [h,h.asymm]
    have sig := sign_tail hra hrb (Or.inr rfl) f j path
      (by rw [rt];exact tx) (by rw [rt]) (by rw [rt,ty];decide)
    have ne : r.x<0 := Int.sign_eq_neg_one_iff_neg.mp
      (by rw [sig.2.1];simp [signals,j3])
    have l := hi (by omega)
    refine ⟨r,hr,ra.symm,rb.symm,ne,by omega,by omega,?_,?_,?_,?_⟩
    · rw [go,go,rt]
      change t.a*t.b=_
      rw [ta,tb]
      rfl
    · rw [go,go,rt]
      change t.a*t.b*t.b=_
      rw [ta,tb]
      rfl
    · rw [go,rt]
      exact ty
    · rw [go,rt]
      exact tw

#print axioms pull_terminal
end ThreeCubesResearch.GURec.State.Shift.Orbit
