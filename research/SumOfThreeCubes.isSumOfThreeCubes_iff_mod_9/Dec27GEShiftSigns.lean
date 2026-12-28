import Dec26GURecGrowth

/-! Control of both signs in the backward reciprocal recurrence. -/
namespace ThreeCubesResearch.GURec.State
namespace Shift

def mixed (a b e f : ℤ) : State ℤ :=
  ⟨a,b,e,f,(b*e^3+f^3+a*b)*e*f⟩

variable {a b e f : ℤ}

theorem strong_mixed (a b : ℤ) (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) :
    (mixed a b e f).Strong := by
  have he' : ∀ z : ℤ, IsCoprime e z :=
    fun _ => ⟨e,0,by rcases he with rfl|rfl <;> ring⟩
  have hf' : ∀ z : ℤ, IsCoprime f z :=
    fun _ => ⟨f,0,by rcases hf with rfl|rfl <;> ring⟩
  refine ⟨?_,he' _,he' _,hf' _,?_,Or.inl ?_⟩
  · rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> dsimp [Valid,mixed] <;> ring
  · rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp [mixed]
  · rcases he with rfl|rfl <;> simp [mixed]

def signals (e f : ℤ) (j : ℕ) : ℤ × ℤ :=
  if j%3=0 then (e,e*f) else if j%3=1 then (f,e) else (e*f,f)

private theorem signals_step (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) (j : ℕ) :
    (signals e f (j+1)).1=(signals e f j).1*(signals e f j).2 ∧
    (signals e f (j+1)).2=(signals e f j).1 ∧ (signals e f j).2^2=1 := by
  have hj : j%3=0 ∧ (j+1)%3=1 ∨ j%3=1 ∧ (j+1)%3=2 ∨ j%3=2 ∧ (j+1)%3=0 := by omega
  rcases hj with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;>
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> norm_num [signals,l,r]

private theorem skip {x y z : ℤ} (ha : 0<a) (hb : 4≤b) (hy : a*b+1< |y|)
    (rel : x*z=y^3+a*b) : x.sign*z.sign=y.sign := by
  have ab := mul_pos ha (show 0<b by omega)
  rw [←Int.sign_mul,rel]
  rcases lt_or_ge y 0 with h|h
  · rw [abs_of_neg h] at hy
    have le : y^3 ≤ y := by
      nlinarith only [mul_nonneg (show 0≤y^2-1 by nlinarith) (show 0≤-y by omega)]
    rw [Int.sign_eq_neg_one_of_neg h,Int.sign_eq_neg_one_of_neg (show y^3+a*b<0 by omega)]
  · rw [abs_of_nonneg h] at hy
    rw [Int.sign_eq_one_of_pos (show 0<y by omega),
      Int.sign_eq_one_of_pos (show 0<y^3+a*b by positivity)]

variable {r : State ℤ}

theorem sign_path (ha : 0<r.a) (hb : 4≤r.b)
    (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) (j : ℕ)
    (path : ∀ i : ℕ, i ≤ j+1 → (r.go i).Strong)
    (ex : (r.go (j+1)).x=e) (ey : (r.go (j+1)).y=f) :
    1< |r.x| ∧ r.x.sign=(signals e f (j+1)).1 ∧ r.y.sign=(signals e f (j+1)).2 := by
  induction j generalizing r with
  | zero =>
    have h : r.Strong := path 0 (by omega)
    have eq := h.valid.exchange
    change r.y=e at ex
    change r.next.y=f at ey
    rw [ex,ey] at eq
    have ab : 4≤r.a*r.b :=
      hb.trans (le_mul_of_one_le_left (by omega) (show 1≤r.a by omega))
    change 1< |r.x| ∧ r.x.sign=f ∧ r.y.sign=e
    have l := le_abs_self r.x
    have d := neg_le_abs r.x
    rw [ex]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> norm_num at eq ⊢ <;> omega
  | succ j ih =>
    have h := path 0 (by omega)
    change r.Strong at h
    have g : r.next.Strong := path 1 (by omega)
    have u : 0<r.next.a := mul_pos ha (show 0<r.b by omega)
    have v : 4≤r.next.b := hb.trans
      (le_mul_of_one_le_left (by omega) (show 1≤r.next.a by omega))
    rw [go_shift] at ex ey
    obtain ⟨hy,sy,sz⟩ := ih u v (fun i hi => by
      rw [←go_shift]
      exact path _ (by omega)) ex ey
    have ht : r.a*r.b+1< |r.y| := g.tall.resolve_left hy.ne'
    have hs := skip ha hb ht h.valid.exchange
    obtain ⟨l,m,w⟩ := signals_step he hf (j+1)
    change r.y.sign=_ at sy
    refine ⟨hy.trans_le h.ordered,?_,sy.trans m.symm⟩
    rw [l,←sy,←sz,←hs]
    rw [←sz] at w
    linear_combination -r.x.sign*w

/-- A last signed unit still fixes the left sign three steps back if
the other terminal entry is arbitrary and nonzero. -/
theorem sign_tail (ha : 0<r.a) (hb : 4≤r.b)
    (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) (j : ℕ)
    (path : ∀ i : ℕ, i ≤ j → (r.go i).Strong)
    (large : 1< |(r.go j).x|)
    (ex : (r.go j).x.sign=f) (ey : (r.go j).y.sign=e) :
    1< |r.x| ∧ r.x.sign=(signals e f (j+1)).1 ∧ r.y.sign=(signals e f (j+1)).2 := by
  induction j generalizing r with
  | zero => exact ⟨large,ex,ey⟩
  | succ j ih =>
    have h : r.Strong := path 0 (by omega)
    have g : r.next.Strong := path 1 (by omega)
    have u : 0<r.next.a := mul_pos ha (show 0<r.b by omega)
    have v : 4≤r.next.b := hb.trans
      (le_mul_of_one_le_left (by omega) (show 1≤r.next.a by omega))
    rw [go_shift] at ex ey large
    obtain ⟨hy,sy,sz⟩ := ih u v (fun i hi => by
      rw [←go_shift]
      exact path _ (by omega)) large ex ey
    have ht : r.a*r.b+1< |r.y| := g.tall.resolve_left hy.ne'
    have hs := skip ha hb ht h.valid.exchange
    obtain ⟨l,m,w⟩ := signals_step he hf (j+1)
    change r.y.sign=_ at sy
    refine ⟨hy.trans_le h.ordered,?_,sy.trans m.symm⟩
    rw [l,←sy,←sz,←hs]
    rw [←sz] at w
    linear_combination -r.x.sign*w

#print axioms sign_tail
#print axioms sign_path
end Shift
end ThreeCubesResearch.GURec.State
