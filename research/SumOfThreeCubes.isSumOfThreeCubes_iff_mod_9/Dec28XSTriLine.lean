import Dec28XSTriPair

/-! With no cancelling pair, any nonzero late tangent updates have full
support and are parallel up to sign. A repeated root in this direction
is an ordinary integer. -/
namespace ThreeCubesResearch.XS.Tri

variable {x y z : Ternary} {i j J : ℕ}

theorem full (xy : x.lim≠ -y.lim) (yz : y.lim≠ -z.lim) (zx : z.lim≠ -x.lim)
    (h : Tangent x y z j) :
    (x.step j=0 ∧ y.step j=0 ∧ z.step j=0) ∨
    (x.step j≠0 ∧ y.step j≠0 ∧ z.step j≠0) := by
  unfold Tangent at h
  by_cases a : x.step j=0
  · have e := pair (j:=j) yz (by simpa [a] using h)
    exact Or.inl ⟨a,e⟩
  by_cases b : y.step j=0
  · have e := pair (j:=j) zx (by simpa [b,add_comm] using h)
    exact (a e.2).elim
  by_cases c : z.step j=0
  · have e := pair (j:=j) xy (by simpa [c] using h)
    exact (a e.1).elim
  exact Or.inr ⟨a,b,c⟩

theorem direction (p : x.step i≠0) (q : x.step j≠0) :
    x.step j=x.step i ∨ x.step j= -x.step i := by
  have := abs_le.mp (x.short i)
  have := abs_le.mp (x.short j)
  omega

theorem normalize {a b c d e : ℤ} {X Y Z : ℤ_[3]}
    (na : (a:ℤ_[3])*X≠0) (nb : (b:ℤ_[3])*Y≠0) (nc : (c:ℤ_[3])*Z≠0)
    (first : (a:ℤ_[3])*X+b*Y+c*Z=0) (second : (a:ℤ_[3])*X+d*Y+e*Z=0)
    (db : d=b ∨ d= -b) (ec : e=c ∨ e= -c) : d=b ∧ e=c := by
  rcases db with rfl|rfl <;> rcases ec with rfl|rfl
  · exact ⟨rfl,rfl⟩
  · push_cast at second
    exact (nc ((mul_eq_zero.mp (show 2*((c:ℤ_[3])*Z)=0 by
      linear_combination first - second)).resolve_left (by norm_num))).elim
  · push_cast at second
    exact (nb ((mul_eq_zero.mp (show 2*((b:ℤ_[3])*Y)=0 by
      linear_combination first - second)).resolve_left (by norm_num))).elim
  · push_cast at second
    exact (na ((mul_eq_zero.mp (show 2*((a:ℤ_[3])*X)=0 by
      linear_combination first + second)).resolve_left (by norm_num))).elim

theorem parallel (h : Tangent x y z i) (g : Tangent x y z j)
    (a : x.step i≠0) (b : y.step i≠0) (c : z.step i≠0)
    (d : x.step j≠0) (e : y.step j≠0) (f : z.step j≠0) :
    x.step i*y.step j=y.step i*x.step j ∧ x.step i*z.step j=z.step i*x.step j := by
  have u : (x.step i:ℤ_[3])*x.lim^2≠0 := fun t => a (contribution t)
  have v : (y.step i:ℤ_[3])*y.lim^2≠0 := fun t => b (contribution t)
  have w : (z.step i:ℤ_[3])*z.lim^2≠0 := fun t => c (contribution t)
  unfold Tangent at h g
  rcases direction a d with r|r
  · rw [r] at g
    obtain ⟨p,q⟩ := normalize u v w h g (direction b e) (direction c f)
    rw [r,p,q]
    constructor <;> ring
  · rw [r,Int.cast_neg] at g
    have t : (x.step i:ℤ_[3])*x.lim^2+(-y.step j:ℤ)*y.lim^2+(-z.step j:ℤ)*z.lim^2=0 := by
      push_cast
      linear_combination -g
    obtain ⟨p,q⟩ := normalize u v w h t (by have := direction b e; omega)
      (by have := direction c f; omega)
    rw [r,←p,←q]
    constructor <;> ring

theorem on_line (a b c : ℤ) (na : a≠0)
    (rel : ∀ j≥J, a*y.step j=b*x.step j ∧ a*z.step j=c*x.step j) :
    ∃ t : ℚ_[3], (x.lim:ℚ_[3])=x.val J+a*t ∧ (y.lim:ℚ_[3])=y.val J+b*t ∧
      (z.lim:ℚ_[3])=z.val J+c*t := by
  have p := affine x y z (-b) a 0 J (fun j hj => by
    have e := congrArg (fun u : ℤ => (u:ℤ_[3])) (rel j hj).1
    push_cast at e
    linear_combination e)
  have q := affine x y z (-c) 0 a J (fun j hj => by
    have e := congrArg (fun u : ℤ => (u:ℤ_[3])) (rel j hj).2
    push_cast at e
    linear_combination e)
  have u := congrArg (fun r : ℤ_[3] => (r:ℚ_[3])) p
  have v := congrArg (fun r : ℤ_[3] => (r:ℚ_[3])) q
  push_cast at u v
  have e : (a:ℚ_[3])≠0 := by exact_mod_cast na
  refine ⟨((x.lim:ℚ_[3])-x.val J)/a,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ e]; ring
  · rw [←mul_div_assoc,←sub_eq_iff_eq_add',eq_div_iff e]
    linear_combination u
  · rw [←mul_div_assoc,←sub_eq_iff_eq_add',eq_div_iff e]
    linear_combination v

theorem integral_root {K : Type*} [Field K] [CharZero K] {t : K} {a b c d : ℤ}
    (ha : a≠0) (small : |a|≤3)
    (eq : (a:K)*t^3+3*b*t^2+3*c*t+d=0) (der : (a:K)*t^2+2*b*t+c=0) :
    ∃ m : ℤ, t=m := by
  obtain ⟨r,rfl⟩ := rational_root t a b c d ha eq der
  have e : (a:ℚ)*r^3+3*b*r^2+3*c*r+d=0 := by
    apply Rat.cast_injective (α:=K)
    push_cast
    exact eq
  have f : (a:ℚ)*r^2+2*b*r+c=0 := by
    apply Rat.cast_injective (α:=K)
    push_cast
    exact der
  have p := double_den r a b c d e f
  have u := Int.le_of_dvd (abs_pos.mpr ha) ((dvd_abs ..).mpr p)
  have h : r.den=1 := by
    by_contra n
    have m : (2:ℤ)≤r.den := by have := r.den_pos; omega
    have := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) m 2
    linarith
  have m := Rat.mul_den_eq_num r
  rw [h,Nat.cast_one,mul_one] at m
  exact ⟨r.num,by exact_mod_cast m⟩

#print axioms parallel
#print axioms on_line
#print axioms integral_root
end ThreeCubesResearch.XS.Tri
