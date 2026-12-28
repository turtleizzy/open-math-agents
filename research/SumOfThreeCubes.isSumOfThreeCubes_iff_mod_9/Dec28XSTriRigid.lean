import Dec28XSTriLine

/-! Arbitrarily slowly growing surplus forces eventual exact equality
at the ordinary balanced ternary prefixes themselves. -/
namespace ThreeCubesResearch.XS.Tri

variable {x y z : Ternary} {i j J : ℕ} {n : ℤ}

def ExactTail (x y z : Ternary) (n : ℤ) : Prop :=
  ∃ M : ℕ, ∀ j≥M, x.val j^3+y.val j^3+z.val j^3=n

theorem rotate (h : ExactTail y z x n) : ExactTail x y z n := by
  obtain ⟨M,t⟩ := h
  exact ⟨M,fun j hj => by linear_combination t j hj⟩

theorem cancel_tail (h : x.lim= -y.lim) (eq : x.lim^3+y.lim^3+z.lim^3=n)
    (ht : ∀ j≥J, Tangent x y z j) : ExactTail x y z n := by
  have s (j : ℕ) (hj : J≤j) : z.step j=0 := by
    have a := ht j hj
    unfold Tangent at a
    rw [h,neg_step h j,Int.cast_neg] at a
    apply contribution
    linear_combination a
  refine ⟨J,?_⟩
  intro j hj
  have e : x.val j= -y.val j := by
    apply x.val_eq (by rw [abs_neg]; exact y.centered j)
    rw [h,Int.cast_neg,←neg_sub']
    exact dvd_neg.mpr (y.error j)
  have u := affine x y z 0 0 1 j (fun k hk => by simp [s k (hj.trans hk)])
  have t : z.lim=z.val j := by simpa using u
  rw [h,t] at eq
  have f : (z.val j:ℤ_[3])^3=n := by linear_combination eq
  have g : z.val j^3=n := by exact_mod_cast f
  rw [e]
  linear_combination g

theorem fixed_tail {a : ℤ} (e : (x.lim:ℚ_[3])=a) :
    ∃ M : ℕ, ∀ j≥M, (x.val j:ℤ_[3])=x.lim := by
  have p : x.lim=(a:ℤ_[3]) := by
    apply PadicInt.ext
    exact_mod_cast e
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (2*|a|) (by decide : (1:ℤ)<3)
  refine ⟨M,?_⟩
  intro j hj
  rw [x.is_int (hM.trans_le (pow_le_pow_right₀ (by decide) hj)) p,p]

theorem integral_tail {a b c : ℤ} (hx : (x.lim:ℚ_[3])=a) (hy : (y.lim:ℚ_[3])=b)
    (hz : (z.lim:ℚ_[3])=c) (eq : x.lim^3+y.lim^3+z.lim^3=n) :
    ExactTail x y z n := by
  obtain ⟨A,ha⟩ := fixed_tail hx
  obtain ⟨B,hb⟩ := fixed_tail hy
  obtain ⟨C,hc⟩ := fixed_tail hz
  refine ⟨A+B+C,?_⟩
  intro j hj
  rw [←ha j (by omega),←hb j (by omega),←hc j (by omega)] at eq
  exact_mod_cast eq

theorem triple_coeff {a b c : ℤ} (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1)
    (na : a≠0) (nb : b≠0) (nc : c≠0) :
    a^3+b^3+c^3≠0 ∧ |a^3+b^3+c^3|≤3 := by
  have t (r : ℤ) (h : |r|≤1) (p : r≠0) : r^3=1 ∨ r^3= -1 := by
    have := abs_le.mp h
    rcases (by omega : r=1 ∨ r= -1) with rfl|rfl <;> norm_num
  have u := t a ha na
  have v := t b hb nb
  have w := t c hc nc
  rw [abs_le]
  omega

theorem line_tail {a b c U V W : ℤ} {t : ℚ_[3]}
    (nz : a^3+b^3+c^3≠0) (small : |a^3+b^3+c^3|≤3)
    (ex : (x.lim:ℚ_[3])=U+a*t) (ey : (y.lim:ℚ_[3])=V+b*t) (ez : (z.lim:ℚ_[3])=W+c*t)
    (ev : (a:ℤ_[3])*x.lim^2+b*y.lim^2+c*z.lim^2=0)
    (h : x.lim^3+y.lim^3+z.lim^3=n) : ExactTail x y z n := by
  let f := a^3+b^3+c^3
  let g := a^2*U+b^2*V+c^2*W
  let k := a*U^2+b*V^2+c*W^2
  let d := U^3+V^3+W^3-n
  have eq := congrArg (fun r : ℤ_[3] => (r:ℚ_[3])) h
  have dt := congrArg (fun r : ℤ_[3] => (r:ℚ_[3])) ev
  push_cast at eq dt
  rw [ex,ey,ez] at eq dt
  have et : (f:ℚ_[3])*t^3+3*g*t^2+3*k*t+d=0 := by
    dsimp [f,g,k,d]
    push_cast
    linear_combination eq
  have der : (f:ℚ_[3])*t^2+2*g*t+k=0 := by
    dsimp [f,g,k]
    push_cast
    linear_combination dt
  obtain ⟨m,rfl⟩ := integral_root nz small et der
  exact integral_tail (a:=U+a*m) (b:=V+b*m) (c:=W+c*m)
    (by push_cast; exact ex) (by push_cast; exact ey) (by push_cast; exact ez) h

theorem rigid (eq : x.lim^3+y.lim^3+z.lim^3=n)
    (ht : ∀ j≥J, Tangent x y z j) : ExactTail x y z n := by
  by_cases xy : x.lim= -y.lim
  · exact cancel_tail xy eq ht
  by_cases yz : y.lim= -z.lim
  · apply rotate
    exact cancel_tail yz (by linear_combination eq)
      (J:=J) (fun j hj => by unfold Tangent; have := ht j hj; unfold Tangent at this; linear_combination this)
  by_cases zx : z.lim= -x.lim
  · apply rotate
    apply rotate
    exact cancel_tail zx (by linear_combination eq)
      (J:=J) (fun j hj => by unfold Tangent; have := ht j hj; unfold Tangent at this; linear_combination this)
  by_cases active : ∃ i≥J, x.step i≠0 ∧ y.step i≠0 ∧ z.step i≠0
  · obtain ⟨i,hi,a,b,c⟩ := active
    have rel (j : ℕ) (hj : J≤j) :
        x.step i*y.step j=y.step i*x.step j ∧ x.step i*z.step j=z.step i*x.step j := by
      rcases full xy yz zx (ht j hj) with ⟨u,v,w⟩|⟨u,v,w⟩
      · simp [u,v,w]
      · exact parallel (ht i hi) (ht j hj) a b c u v w
    obtain ⟨t,e,f,g⟩ := on_line _ _ _ a rel
    obtain ⟨nz,sm⟩ := triple_coeff (x.short i) (y.short i) (z.short i) a b c
    exact line_tail nz sm e f g (ht i hi) eq
  · have fixed (j : ℕ) (hj : J≤j) : x.step j=0 ∧ y.step j=0 ∧ z.step j=0 :=
      (full xy yz zx (ht j hj)).resolve_right (fun s => active ⟨j,hj,s⟩)
    refine ⟨J,?_⟩
    intro j hj
    have u : x.lim=x.val j := by
      simpa using affine x y z 1 0 0 j (fun k hk => by simp [(fixed k (hj.trans hk)).1])
    have v : y.lim=y.val j := by
      simpa using affine x y z 0 1 0 j (fun k hk => by simp [(fixed k (hj.trans hk)).2.1])
    have w : z.lim=z.val j := by
      simpa using affine x y z 0 0 1 j (fun k hk => by simp [(fixed k (hj.trans hk)).2.2])
    rw [u,v,w] at eq
    exact_mod_cast eq

theorem eventual_exact (h : Accurate x y z n) : ExactTail x y z n := by
  obtain ⟨J,t⟩ := tangent x y z h
  exact rigid (value x y z h) (J:=J) t

theorem exact_iff_ternary (n : ℤ) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔ ∃ x y z : Ternary, Accurate x y z n := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    obtain ⟨A,ha⟩ := eventually_fixed a
    obtain ⟨B,hb⟩ := eventually_fixed b
    obtain ⟨C,hc⟩ := eventually_fixed c
    refine ⟨digits a,digits b,digits c,fun r => ⟨A+B+C,?_⟩⟩
    intro j hj
    rw [ha j (by omega),hb j (by omega),hc j (by omega),sub_self]
    exact dvd_zero _
  · rintro ⟨x,y,z,h⟩
    obtain ⟨M,p⟩ := eventual_exact h
    exact ⟨x.val M,y.val M,z.val M,(p M le_rfl).symm⟩

#print axioms rigid
#print axioms eventual_exact
#print axioms exact_iff_ternary
end ThreeCubesResearch.XS.Tri
