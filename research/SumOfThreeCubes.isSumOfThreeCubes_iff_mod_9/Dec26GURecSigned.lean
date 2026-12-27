import Dec26GURecNorm

/-! Fixed-level reciprocal factors with arbitrary height. -/
namespace ThreeCubesResearch.GURec

structure Row (n s K Q R L : ℤ) : Prop where
  sum : n=K^3+s*R
  prod : 4*n=s^3+K*Q
  left : Q=4*K^2+s*L
  right : 4*R=s^2+K*L
  pair : IsCoprime s K
  unit : IsCoprime s (4*n)
  other : IsCoprime K (4*n)

variable {n s K Q R L e : ℤ}

theorem Row.small_root (r : Row n s K Q R L) : s∣Q^3-64*n^2 :=
  ⟨L*(Q^2+Q*(4*K^2)+(4*K^2)^2)-64*R*(K^3+n),by
    linear_combination (Q^2+Q*(4*K^2)+(4*K^2)^2)*r.left -64*(K^3+n)*r.sum⟩

theorem Row.small_cp (r : Row n s K Q R L) : IsCoprime s Q := by
  have h : IsCoprime s (4*K^2) := r.unit.of_mul_right_left.mul_right r.pair.pow_right
  obtain ⟨u,v,p⟩ := h
  exact ⟨u-v*L,v,by linear_combination p+v*r.left⟩

theorem row {p : State ℤ} (h : p.Strong) (ea : p.a=n) (eb : p.b=4) (ny : p.y≠0) :
    ∃ R : ℤ, Row n (-p.y) (-p.x) (-p.next.y) R p.l := by
  let s := -p.y
  let K := -p.x
  let Q := -p.next.y
  have eq := h.valid.exchange
  have x := h.first
  have y := h.last
  rw [ea,eb,mul_comm n] at eq x y
  have e1 : 4*n=s^3+K*Q := by unfold s K Q;linear_combination -eq
  have e2 : Q=4*K^2+s*p.l := by unfold Q K s;dsimp [State.next];rw [eb];ring
  have u : IsCoprime s (4*n) := by simpa [s,IsCoprime.neg_left_iff] using y
  have v : IsCoprime K (4*n) := by simpa [K,IsCoprime.neg_left_iff] using x
  have c : IsCoprime s K := by
    obtain ⟨i,j,hc⟩ := h.pair
    exact ⟨-j,-i,by unfold s K;linear_combination hc⟩
  have d : s∣n-K^3 :=
    u.of_mul_right_left.dvd_of_dvd_mul_left ⟨s^2+K*p.l,by linear_combination e1+K*e2⟩
  obtain ⟨R,hr⟩ := d
  refine ⟨R,by unfold K s at hr;linear_combination hr,e1,e2,?_,c,u,v⟩
  change 4*R=s^2+K*p.l
  apply mul_left_cancel₀ (show s≠0 from neg_ne_zero.mpr ny)
  linear_combination e1+K*e2-4*hr

structure Lifted (n s K Q R L : ℤ) : Prop extends Row n s K Q R L where
  gap_s : |Q|^2 < |s|
  gap_K : |s|^2 < |K|
  norm_s : Factor n s K
  norm_K : Factor (4*n) K s

theorem large_row (hn : 0<n) (he : e=1 ∨ e= -1) {N : ℕ} (hnz : N≠0)
    (hc : IsCoprime (n*4) (N:ℤ)) (H : ℤ) :
    ∃ s K Q R L : ℤ, Lifted n s K Q R L ∧
      H< |s| ∧ H< |K| ∧ H< |Q| ∧
      s ≡ e [ZMOD (N:ℤ)] ∧ K ≡ e [ZMOD (N:ℤ)] ∧
      s ≡ e [ZMOD (n*4)] ∧ K ≡ e [ZMOD (n*4)] := by
  have he' : -e=1 ∨ -e= -1 := by omega
  obtain ⟨p,st,ea,eb,hx,hy,hq,t,u,v,w,k,hk,ex,ey,path⟩ :=
    State.produce_with_seed hn he' hnz hc (max H 1)
  have py : 1< |p.y| := (le_max_right _ _).trans_lt hy
  have pq : 1< |p.next.y| := (le_max_right _ _).trans_lt hq
  have ny : p.y≠0 := abs_pos.mp (by omega)
  have ha : 0<p.a := ea.symm ▸ hn
  have hb : 4≤p.b := eb.ge
  obtain ⟨hn₁,hn₂⟩ := State.next_pos ha hb
  have gk := State.square_gap ha hb st (path 1 (by omega)) py
  have gs := State.square_gap hn₁ hn₂ (path 1 (by omega)) (path 2 (by omega)) pq
  obtain ⟨as',ak⟩ := State.lift_path ha hb he' ex ey path
  rw [ea] at as' ak
  rw [eb,mul_comm] at ak
  obtain ⟨R,r⟩ := row st ea eb ny
  refine ⟨_,_,_,R,_,⟨r,?_,?_,as'.sign,ak.sign⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_neg,abs_neg];exact gs
  · rw [abs_neg,abs_neg];exact gk
  · rw [abs_neg];exact (le_max_left _ _).trans_lt hy
  · rw [abs_neg];exact (le_max_left _ _).trans_lt hx
  · rw [abs_neg];exact (le_max_left _ _).trans_lt hq
  · simpa using u.neg
  · simpa using t.neg
  · simpa using w.neg
  · simpa using v.neg

#print axioms large_row
end ThreeCubesResearch.GURec
