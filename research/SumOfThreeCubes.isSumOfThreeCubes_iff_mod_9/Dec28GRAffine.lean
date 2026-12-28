import Dec28GRChart

/-!
Affine rational triples in a quadratic algebra. The target 3(m+t) is linear.
The even and odd remainders after replacing D² by U+Vt+Wt² are required to
vanish identically in t. No nonsingularity hypothesis is needed.
-/

namespace ThreeCubesResearch.GRConic

variable {m e x y z X Y Z : ℤ}
variable {U V W a b c u v w i j k d : ℚ}

theorem cyclic (h : i^3+j^3+k^3=0) :
    (i+j=0 ∧ k=0) ∨ (j+k=0 ∧ i=0) ∨ (k+i=0 ∧ j=0) := by
  have pair : ∀ x y : ℚ, x^3+y^3=0 → x+y=0 := by
    intro x y e
    have g : x= -y := (show Odd 3 by decide).pow_injective (by linear_combination e)
    linarith
  by_cases hi : i=0
  · subst i;exact Or.inr (Or.inl ⟨pair j k (by linear_combination h),rfl⟩)
  by_cases hj : j=0
  · subst j;exact Or.inr (Or.inr ⟨pair k i (by linear_combination h),rfl⟩)
  by_cases hk : k=0
  · subst k;exact Or.inl ⟨pair i j (by linear_combination h),rfl⟩
  exact False.elim ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    i j (-k) hi hj (neg_ne_zero.mpr hk) (by linear_combination h))

private theorem impossible (h : i+j=0) (h' : k=0)
    (h₁ : i*a^2+j*b^2+k*c^2=1) (h₂ : i^2*a+j^2*b+k^2*c=0) : False := by
  have hj : j = -i := by linarith only [h]
  rw [hj,h'] at h₁ h₂
  have g : i^2*(a+b)=0 := by linear_combination h₂
  rcases mul_eq_zero.mp g with hn|hn
  · have hi := eq_zero_of_pow_eq_zero hn
    rw [hi] at h₁
    norm_num at h₁
  · have ha : a= -b := by linarith only [hn]
    rw [ha] at h₁
    linarith only [h₁]

theorem noLine (m a b c i j k : ℚ)
    (h : ∀ t : ℚ, (a+i*t)^3+(b+j*t)^3+(c+k*t)^3=3*(m+t)) : False := by
  have h₃ : i^3+j^3+k^3=0 := by
    linear_combination (h 2-3*(h 1)+3*(h 0)-h (-1))/6
  have h₂ : i^2*a+j^2*b+k^2*c=0 := by
    linear_combination (h 1+h (-1)-2*(h 0))/6
  have h₁ : i*a^2+j*b^2+k*c^2=1 := by
    linear_combination (h 1)/3-(h (-1))/9-(h 2)/18-(h 0)/6
  rcases cyclic h₃ with ⟨hj,hk⟩|⟨hk,hi⟩|⟨hi,hj⟩
  · exact impossible hj hk h₁ h₂
  · apply impossible (a:=b) (b:=c) (c:=a) hk hi <;> first | linear_combination h₁ | linear_combination h₂
  · apply impossible (a:=c) (b:=a) (c:=b) hi hj <;> first | linear_combination h₁ | linear_combination h₂

def row (m : ℤ) (U V W a b c u v w i j k : ℚ) : Prop :=
  ∀ t : ℚ,
    (a+u*t)^3+(b+v*t)^3+(c+w*t)^3+
      3*((a+u*t)*i^2+(b+v*t)*j^2+(c+w*t)*k^2)*(U+V*t+W*t^2)=3*(m+t) ∧
    3*((a+u*t)^2*i+(b+v*t)^2*j+(c+w*t)^2*k)+
      (i^3+j^3+k^3)*(U+V*t+W*t^2)=0

theorem row.turn (h : row m U V W a b c u v w i j k) :
    row m U V W b c a v w u j k i := by
  intro t
  constructor
  · linear_combination (h t).1
  · linear_combination (h t).2

theorem row.vertical (h : row m U V W a b c u v w i j k) : i^3+j^3+k^3=0 := by
  by_contra he
  let A := -3*(a*i^2+b*j^2+c*k^2)/(i^3+j^3+k^3)
  let B := -3*(u*i^2+v*j^2+w*k^2)/(i^3+j^3+k^3)
  apply noLine m (a+i*A) (b+j*A) (c+k*A) (u+i*B) (v+j*B) (w+k*B)
  intro t
  have p : 3*((a+u*t)*i^2+(b+v*t)*j^2+(c+w*t)*k^2)+
      (i^3+j^3+k^3)*(A+B*t)=0 := by
    unfold A B
    field_simp
    ring
  linear_combination (h t).1+(A+B*t)*(h t).2+((A+B*t)^2-(U+V*t+W*t^2))*p

theorem row.pair (hm : ¬3∣m)
    (h : row m U V W a b c u v w i j k) (hj : i+j=0) (hk : k=0) :
    a=b ∧ u=v := by
  have hj' : j= -i := by linarith only [hj]
  subst j k
  have hi : i≠0 := by
    intro ho
    subst i
    apply noLine m a b c u v w
    intro t
    linear_combination (h t).1
  have ha : a+b≠0 := by
    intro hn
    have he : a= -b := by linarith only [hn]
    subst a
    have hh : c^3=3*m := by linear_combination (h 0).1
    obtain ⟨p,q,_,hq,hp,_⟩ := scalar hm c
    apply (show (q:ℚ)≠0 by exact_mod_cast (show q≠0 by omega))
    linear_combination -hp/3-p*hh/3
  have hb : a=b := by
    apply mul_left_cancel₀ (mul_ne_zero hi ha)
    linear_combination (h 0).2/3
  subst b
  refine ⟨rfl,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hi ha)
  linear_combination ((h 1).2-(h (-1)).2)/6

/-- The mark at t=0 equals (x/e,y/e,z/e) in some affine solution. -/
def affine (m e x y z : ℤ) (U V W : ℚ) : Prop :=
  ∃ a b c u v w i j k d : ℚ, row m U V W a b c u v w i j k ∧
    d^2=U ∧ (x:ℚ)=e*(a+i*d) ∧ (y:ℚ)=e*(b+j*d) ∧ (z:ℚ)=e*(c+k*d)

private theorem choosePair (hm : ¬3∣m)
    (h : row m U V W a b c u v w i j k)
    (hd : d^2=U) (hx : (x:ℚ)=e*(a+i*d)) (hy : (y:ℚ)=e*(b+j*d)) (hz : (z:ℚ)=e*(c+k*d))
    (hj : i+j=0) (hk : k=0) :
    marked m e (x+y) (x-y) z U V W := by
  obtain ⟨hb,hv⟩ := h.pair hm hj hk
  have hj' : j= -i := by linarith only [hj]
  subst j k b v
  refine ⟨2*a,c,2*u,w,4*i^2,?_,?_,?_,?_⟩
  · intro t
    linear_combination 4*(h t).1
  · push_cast;linear_combination hx+hy
  · linear_combination hz
  · push_cast
    rw [hx,hy,←hd]
    ring

theorem affine.mark (hm : ¬3∣m) (h : affine m e x y z U V W) :
    ∃ s d c : ℤ, marked m e s d c U V W ∧
      (3∣s ∧ 3∣d ∧ 3∣c → 3∣x ∧ 3∣y ∧ 3∣z) := by
  obtain ⟨a,b,c,u,v,w,i,j,k,d,h,hd,hx,hy,hz⟩ := h
  rcases cyclic h.vertical with ⟨hj,hk⟩|⟨hk,hi⟩|⟨hi,hj⟩
  · exact ⟨_,_,_,choosePair hm h hd hx hy hz hj hk,by omega⟩
  · exact ⟨_,_,_,choosePair hm h.turn hd hy hz hx hk hi,by omega⟩
  · exact ⟨_,_,_,choosePair hm h.turn.turn hd hz hx hy hi hj,by omega⟩

/-- An integral mark and a mark with a pole at three cannot both occur in
    rational affine triples on the same quadratic cover with target 3(m+t). -/
theorem no_affine_transfer (hm : ¬3∣m) (he : e≠0) (he₃ : 3∣e)
    (h₀ : ¬(3∣x ∧ 3∣y ∧ 3∣z))
    (h : affine m e x y z U V W) (h' : affine m 1 X Y Z U V W) : False := by
  obtain ⟨s,d,c,h,hc⟩ := h.mark hm
  obtain ⟨S,D,C,h',_⟩ := h'.mark hm
  exact marked.rigid hm he he₃ (mt hc h₀) h h'

#print axioms cyclic
#print axioms noLine
#print axioms row.vertical
#print axioms affine.mark
#print axioms no_affine_transfer

end ThreeCubesResearch.GRConic
