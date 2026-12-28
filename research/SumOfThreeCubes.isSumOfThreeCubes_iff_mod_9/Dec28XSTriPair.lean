import Dec28XSTriDigits

/-! The only active two-coordinate tangent step of a balanced ternary
expansion is an exchange of an exactly cancelling pair. -/
namespace ThreeCubesResearch.XS.Tri

theorem int_squares {a b : ℤ} {j : ℕ} (h : (3:ℤ)^(2*j)∣a^2+b^2) :
    (3:ℤ)^j∣a ∧ (3:ℤ)^j∣b := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    have u : (3:ℤ)∣a^2+b^2 := (dvd_pow_self _ (by omega : 2*(j+1)≠0)).trans h
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2) 3).mpr (by simpa using u)
    push_cast at t
    have table : ∀ x y : ZMod 3, x^2+y^2=0 → x=0 ∧ y=0 := by decide
    obtain ⟨p,q⟩ := table _ _ t
    obtain ⟨x,rfl⟩ : (3:ℤ)∣a := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp p
    obtain ⟨y,rfl⟩ : (3:ℤ)∣b := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp q
    rw [Nat.mul_succ,pow_add,show (3*x)^2+(3*y)^2=(x^2+y^2)*3^2 by ring] at h
    obtain ⟨s,r⟩ := ih ((mul_dvd_mul_iff_right (by decide : (3:ℤ)^2≠0)).mp h)
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left _ s,mul_dvd_mul_left _ r⟩

variable {x y z : Ternary} {j J : ℕ} {n : ℤ}

theorem sum_sq_zero (h : x.lim^2+y.lim^2=0) : x.lim=0 ∧ y.lim=0 := by
  have d (k : ℕ) : (3:ℤ)^k∣x.val (2*k) ∧ (3:ℤ)^k∣y.val (2*k) := by
    have e := congrArg (PadicInt.toZModPow (2*k)) h
    simp only [map_add,map_pow,map_zero,x.read le_rfl,y.read le_rfl] at e
    apply int_squares
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val (2*k)^2+y.val (2*k)^2) (3^(2*k))).mp
      (by push_cast; exact e)
    simpa using a
  constructor
  · apply PadicInt.ext_of_toZModPow.mp
    intro k
    rw [x.read (by omega : k≤2*k),map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using (d k).1
  · apply PadicInt.ext_of_toZModPow.mp
    intro k
    rw [y.read (by omega : k≤2*k),map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using (d k).2

theorem eq_step (h : x.lim=y.lim) (j : ℕ) : x.step j=y.step j := by
  have e (i : ℕ) := x.val_eq (y.centered i) (by rw [h]; exact y.error i)
  have t := e (j+1)
  rw [x.next,y.next,e j,add_right_inj] at t
  exact mul_left_cancel₀ (by positivity : (3:ℤ)^j≠0) t

theorem neg_step (h : x.lim= -y.lim) (j : ℕ) : x.step j= -y.step j := by
  have e (i : ℕ) : x.val i= -y.val i := by
    apply x.val_eq (by rw [abs_neg]; exact y.centered i)
    rw [h,Int.cast_neg,← neg_sub']
    exact dvd_neg.mpr (y.error i)
  have t := e (j+1)
  rw [x.next,y.next,e j] at t
  exact mul_left_cancel₀ (by positivity : (3:ℤ)^j≠0)
    (by linear_combination t)

theorem zero_step (h : x.lim=0) (j : ℕ) : x.step j=0 := by
  have e := neg_step (x:=x) (y:=x) (by rw [h,neg_zero]) j
  omega

theorem contribution (h : (x.step j:ℤ_[3])*x.lim^2=0) : x.step j=0 := by
  rcases mul_eq_zero.mp h with a|a
  · exact_mod_cast a
  · exact zero_step (sq_eq_zero_iff.mp a) j

theorem pair (ne : x.lim≠ -y.lim)
    (h : (x.step j:ℤ_[3])*x.lim^2+y.step j*y.lim^2=0) :
    x.step j=0 ∧ y.step j=0 := by
  by_cases a : x.step j=0
  · exact ⟨a,contribution (by simpa [a] using h)⟩
  by_cases b : y.step j=0
  · exact ⟨contribution (by simpa [b] using h),b⟩
  have d : (x.step j:ℤ_[3])≠0 := by exact_mod_cast a
  have e : y.step j=x.step j ∨ y.step j= -x.step j := by
    have := abs_le.mp (x.short j)
    have := abs_le.mp (y.short j)
    omega
  rcases e with e|e
  · rw [e,←mul_add] at h
    obtain ⟨u,v⟩ := sum_sq_zero ((mul_eq_zero.mp h).resolve_left d)
    exact ⟨zero_step u _,zero_step v _⟩
  · rw [e,Int.cast_neg,neg_mul,←sub_eq_add_neg,←mul_sub] at h
    have t := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left d)
    have eq := eq_step ((sq_eq_sq_iff_eq_or_eq_neg.mp t).resolve_right ne) j
    omega

def Tangent (x y z : Ternary) (j : ℕ) : Prop :=
  (x.step j:ℤ_[3])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2=0

theorem cancel (h : x.lim= -y.lim) (eq : x.lim^3+y.lim^3+z.lim^3=n)
    (ht : ∀ j≥J, Tangent x y z j) : Represented n := by
  have s (j : ℕ) (hj : J≤j) : z.step j=0 := by
    have a := ht j hj
    unfold Tangent at a
    rw [h,neg_step h j,Int.cast_neg] at a
    apply contribution
    linear_combination a
  have u := affine x y z 0 0 1 J (fun j hj => by simp [s j hj])
  have t : z.lim=z.val J := by simpa using u
  rw [h,t] at eq
  have f : (z.val J:ℤ_[3])^3=n := by linear_combination eq
  have g : z.val J^3=n := by exact_mod_cast f
  exact ⟨0,0,z.val J,by simp [g]⟩

#print axioms pair
#print axioms cancel
end ThreeCubesResearch.XS.Tri
