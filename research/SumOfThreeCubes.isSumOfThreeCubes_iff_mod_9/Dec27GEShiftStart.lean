import Dec27GEShiftSigns

/-! The terminal signs also prescribe the residue of the first reciprocal pair. -/
namespace ThreeCubesResearch.GURec.State.Shift

structure Ready (n H : ℤ) (r : State ℤ) : Prop where
  row : r.Strong
  ea : r.a=n^2
  eb : r.b=2*n^3
  neg : r.x<0
  lx : H< |r.x|
  ly : H< |r.y|

def base (n : ℤ) : State ℤ := ⟨n^2,2*n^3,-1,0,-1⟩

variable {n H e f : ℤ} {j : ℕ}

theorem start (hn : 1<n) (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1)
    (hj : H<(j:ℤ)) (jp : 0<j) (se : (signals e f j).1= -1) :
    ∃ r : State ℤ, Ready n H r ∧ (r.go j).x=e ∧ (r.go j).y=f := by
  let s := base n
  have ha : 0<s.a := by change 0<n^2; positivity
  have hb : 4 ≤ s.b := by
    change 4≤2*n^3
    have : (2:ℤ)^3 ≤ n^3 := by gcongr; omega
    omega
  let q := mixed (s.go j).a (s.go j).b e f
  have hq : q.Strong := strong_mixed _ _ he hf
  obtain ⟨r,hr,ea,eb,eq,lo,hi,_,path⟩ := pull_path ha hb j hq rfl rfl
  have ex : (r.go j).x=e := by rw [eq];rfl
  have ey : (r.go j).y=f := by rw [eq];rfl
  have ey1 := hi jp
  have xx : |q.x|=1 := by rcases he with rfl|rfl <;> simp [q,mixed]
  refine ⟨r,⟨hr,ea.symm,eb.symm,?_,by omega,by omega⟩,ex,ey⟩
  have hra : 0<r.a := ea ▸ ha
  have hrb : 4≤r.b := eb ▸ hb
  cases j with
  | zero => omega
  | succ k =>
    exact Int.sign_eq_neg_one_iff_neg.mp
      ((sign_path hra hrb he hf k path ex ey).2.1.trans se)

private theorem mixed_bad {p : State (ZMod 3)} {f : ZMod 3}
    (h : p.Valid) (hz : p.a*p.b=0) (hf : f=1 ∨ f= -1) (k : ℕ)
    (ex : (p.go (3*k)).x= -1) (ey : (p.go (3*k)).y=f) :
    p.x= -1 ∧ p.y=f := by
  induction k with
  | zero => exact ⟨ex,ey⟩
  | succ k ih =>
    rw [Nat.mul_succ,go_add] at ex ey
    let s := p.go (3*k)
    change s.next.next.y= -1 at ex
    change s.next.next.next.y=f at ey
    have h1 : s.Valid := h.travel _
    have h2 : s.a*s.b=0 := zero_go hz _
    have a := h1.exchange
    have b := h1.step.exchange
    have c := h1.step.step.exchange
    rw [h2,add_zero] at a
    rw [zero_step h2,add_zero,ex] at b
    rw [zero_step (zero_step h2),add_zero,ey,ex] at c
    change s.y*(-1)=s.next.y^3 at b
    change s.next.y*f=(-1)^3 at c
    have d : s.next.y= -f := by
      rcases hf with rfl|rfl <;> first | linear_combination c | linear_combination -c
    rw [d] at a b
    have u : s.y=f := by rcases hf with rfl|rfl <;> linear_combination -b
    rw [u] at a
    exact ih (by change s.x= -1; rcases hf with rfl|rfl <;>
      first | linear_combination a | linear_combination -a) u

theorem bad (hn : 1<n) (hn3 : (n:ZMod 3)=0) (hf : f=1 ∨ f= -1) (H : ℤ) :
    ∃ r : State ℤ, Ready n H r ∧ (r.x:ZMod 3)= -1 ∧ (r.y:ZMod 3)=f := by
  let k := H.natAbs+1
  have se : (signals (-1) f (3*k)).1= -1 := by simp [signals]
  obtain ⟨r,h,ex,ey⟩ := start hn (Or.inr rfl) hf
    (show H<((3*k:ℕ):ℤ) by unfold k; omega) (by unfold k; omega) se
  have hz : (reduce 3 r).a*(reduce 3 r).b=0 := by
    simp [reduce,h.ea,hn3]
  have hf' : (f:ZMod 3)=1 ∨ (f:ZMod 3)= -1 := by rcases hf with rfl|rfl <;> simp
  have l := mixed_bad (reduce_valid h.row.valid 3) hz hf' k
  rw [←reduce_go] at l
  exact ⟨r,h,l (by simp [reduce,ex]) (by simp [reduce,ey])⟩

private theorem prepare {z : ZMod 3} (hz : z≠0) :
    let p : State (ZMod 3) := ⟨z^2,2*z^3,-1,0,-1⟩
    p.Valid ∧ IsUnit (p.a*p.b) ∧
      ∃ (e f : ℤ) (j : ℕ), (e=1 ∨ e= -1) ∧ (f=1 ∨ f= -1) ∧ j%3=2 ∧ e*f= -1 ∧
        (p.go j).x=e ∧ (p.go j).y=f := by
  have zz : z=1 ∨ z= -1 := by revert z; decide
  rcases zz with rfl|rfl
  · refine ⟨?_,isUnit_iff_ne_zero.mpr ?_,1,-1,2,Or.inl rfl,Or.inr rfl,by decide,by decide,?_⟩
    · simp [Valid]
    · decide
    · decide
  · refine ⟨?_,isUnit_iff_ne_zero.mpr ?_,-1,1,5,Or.inr rfl,Or.inl rfl,by decide,by decide,?_⟩
    · simp [Valid]
    · decide
    · decide

theorem good (hn : 1<n) (hn3 : (n:ZMod 3)≠0) (H : ℤ) :
    ∃ r : State ℤ, Ready n H r ∧ (r.x:ZMod 3)= -1 ∧ (r.y:ZMod 3)=0 ∧
      (r.l:ZMod 3)= -1 := by
  let s : State (ZMod 3) := ⟨(n:ZMod 3)^2,2*(n:ZMod 3)^3,-1,0,-1⟩
  obtain ⟨(hs:s.Valid),(u:IsUnit (s.a*s.b)),e,f,j,he,hf,hj,ef,
    (ex:(s.go j).x=e),(ey:(s.go j).y=f)⟩ := prepare hn3
  obtain ⟨k,hk,ret⟩ := returns hs u H.natAbs
  let m := 3*k+j
  have se : (signals e f m).1= -1 := by
    have h : m%3=2 := by unfold m; omega
    simp [signals,h,ef]
  obtain ⟨r,h,rx,ry⟩ := start hn he hf
    (show H<(m:ℤ) by unfold m; omega) (by unfold m; omega) se
  have ret' : s.go m=s.go j := by unfold m;rw [go_add,ret]
  have ea : (reduce 3 r).a=s.a := by simp [reduce,s,h.ea]
  have eb : (reduce 3 r).b=s.b := by simp [reduce,s,h.eb]
  have coeff (i : ℕ) : ((reduce 3 r).go i).a=(s.go i).a ∧
      ((reduce 3 r).go i).b=(s.go i).b := by
    induction i with
    | zero => exact ⟨ea,eb⟩
    | succ i ih => simp [go,next,ih.1,ih.2]
  have eq : s=reduce 3 r := by
    have hv := reduce_valid h.row.valid 3
    apply go_cancel hs hv u m
    obtain ⟨a,b⟩ := coeff m
    have l : ((reduce 3 r).go m).x=(s.go m).x := by
      rw [←reduce_go,ret',ex]
      simp [reduce,rx]
    have t : ((reduce 3 r).go m).y=(s.go m).y := by
      rw [←reduce_go,ret',ey]
      simp [reduce,ry]
    symm
    refine State.ext a b l t ?_
    have vl := hv.travel m
    have vr := hs.travel m
    unfold Valid at vl vr
    rw [a,b,l,t] at vl
    have xu : (s.go m).x≠0 := by
      rw [ret',ex]
      rcases he with rfl|rfl <;> simp
    have yu : (s.go m).y≠0 := by
      rw [ret',ey]
      rcases hf with rfl|rfl <;> simp
    exact mul_right_cancel₀ xu (mul_right_cancel₀ yu (vl.trans vr.symm))
  exact ⟨r,h,congrArg x eq.symm,congrArg y eq.symm,congrArg l eq.symm⟩

#print axioms bad
#print axioms good
end ThreeCubesResearch.GURec.State.Shift
