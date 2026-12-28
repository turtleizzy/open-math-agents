import Dec28GRConic

/-!
An affine chart on a common quadratic cover at M = m.
The first derivative determines whether the three coordinates have poles at three.
-/

namespace ThreeCubesResearch.GRConic

variable {m e s d z x y a b c : ℤ}
variable {S Z A B G U V W : ℚ}

/-- Rational parameters at the value where the pair sum vanishes. -/
theorem scalar (hm : ¬3∣m) (w : ℚ) :
    ∃ p q r : ℤ, ¬3∣q ∧ (p:ℚ)*(3*m-w^3)=3*q ∧ (p:ℚ)*w=3*r := by
  let a := w.num
  let b := (w.den:ℤ)
  have hw : w=(a:ℚ)/b := by unfold a b; rw [Int.cast_natCast,Rat.num_div_den]
  have hb : (b:ℚ)≠0 := by unfold b; exact_mod_cast w.den_ne_zero
  have hc : IsCoprime a b := w.isCoprime_num_den
  rw [hw]
  by_cases ha : 3∣a
  · have hb' : ¬3∣b := fun h => Int.prime_three.not_isUnit (hc.isUnit_of_dvd' ha h)
    have hn : ¬3∣m*b^3 := fun h =>
      (Int.prime_three.dvd_or_dvd h).elim hm (fun hv => hb' (Int.prime_three.dvd_of_dvd_pow hv))
    obtain ⟨t,ht⟩ := ha
    refine ⟨b^3,m*b^3-9*t^3,b^2*t,by omega,?_,?_⟩ <;>
      rw [ht] <;> push_cast <;> field_simp
    ring
  · have hn : ¬3∣a^3 := fun h => ha (Int.prime_three.dvd_of_dvd_pow h)
    refine ⟨3*b^3,3*(m*b^3)-a^3,b^2*a,by omega,?_,?_⟩ <;>
      push_cast <;> field_simp

/-- The three rational functions are (S+At ± 2iD)/2 and Z+Bt, with G=4i².
    The following proof also works if the multiplier G is not a square. -/
def chart (m : ℤ) (S Z A B G U V W : ℚ) : Prop :=
  ∀ t : ℚ, (S+A*t)^3+3*(S+A*t)*G*(U+V*t+W*t^2)+4*(Z+B*t)^3=12*(m+t)

theorem chart.base (h : chart m S Z A B G U V W) :
    S^3+3*S*G*U+4*Z^3=12*m := by
  simpa only [mul_zero,add_zero,zero_pow (by decide : 2≠0)] using h 0

theorem chart.linear (h : chart m S Z A B G U V W) :
    A*S^2+A*G*U+S*G*V+4*B*Z^2=4 := by
  linear_combination (h 1)/3-(h (-1))/9-(h 2)/18-(h 0)/6

theorem chart.nonzero (hm : ¬3∣m) (h : chart m S Z A B G U V W) : S≠0 := by
  obtain ⟨p,q,_,hq,hp,_⟩ := scalar hm Z
  have hn : (q:ℚ)≠0 := by exact_mod_cast (show q≠0 by omega)
  intro hs
  rw [hs] at h
  apply hn
  linear_combination -hp/3-p*h.base/12

theorem chart.slopes (hm : ¬3∣m) (h : chart m S Z A B G U V W) :
    ∃ p q r : ℤ, ¬3∣q ∧ (p:ℚ)*S=q*A ∧ (p:ℚ)*Z-3*r=q*B := by
  by_cases ha : A=0
  · subst A
    have hb : B^3=0 := by
      linear_combination ((h 2)-3*(h 1)+3*(h 0)-(h (-1)))/24
    have hb₀ := eq_zero_of_pow_eq_zero hb
    exact ⟨0,1,0,by decide,by simp,by simp [hb₀]⟩
  let w := Z+B*(-S/A)
  have he : 3*(m+-S/A)=w^3 := by
    have hc := h (-S/A)
    rw [show S+A*(-S/A)=0 by field_simp;ring] at hc
    unfold w
    linear_combination -hc/4
  obtain ⟨p,q,r,hq,hp,hr⟩ := scalar hm w
  have hs : (p:ℚ)*S=q*A := by
    rw [←he] at hp
    field_simp at hp
    linear_combination hp
  refine ⟨p,q,r,hq,hs,?_⟩
  unfold w at hr
  field_simp at hr
  apply mul_right_cancel₀ ha
  linear_combination hr+B*hs

theorem chart.link (hm : ¬3∣m) (h : chart m S Z A B G U V W)
    (hs : (s:ℚ)=e*S) (hz : (z:ℚ)=e*Z) (hd : (d:ℚ)^2=(e:ℚ)^2*G*U) :
    ∃ p q r : ℤ, ¬3∣q ∧ (bot s d q:ℚ)*V=(top m e s d z p q r:ℚ)*U := by
  obtain ⟨p,q,r,hq,hp,hr⟩ := h.slopes hm
  have hh : q*S*G*V=2*p*S*G*U+4*(q-3*m*(p:ℚ)+3*r*Z^2) := by
    linear_combination q*h.linear-p*h.base+(S^2+G*U)*hp+4*Z^2*hr
  refine ⟨p,q,r,hq,?_⟩
  unfold top bot
  push_cast
  rw [hs,hz,hd]
  linear_combination (e:ℚ)^3*U*hh

/-- An integral choice of scale e for one marked point in the chart. -/
def marked (m e s d z : ℤ) (U V W : ℚ) : Prop :=
  ∃ S Z A B G : ℚ, chart m S Z A B G U V W ∧
    (s:ℚ)=e*S ∧ (z:ℚ)=e*Z ∧ (d:ℚ)^2=(e:ℚ)^2*G*U

theorem marked.source (h : marked m e s d z U V W) :
    s^3+3*s*d^2+4*z^3=12*m*e^3 := by
  obtain ⟨S,Z,A,B,G,h,hs,hz,hd⟩ := h
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [hs,hz,hd]
  linear_combination (e:ℚ)^3*h.base

theorem marked.rigid (hm : ¬3∣m) (he : e≠0) (he₃ : 3∣e)
    (h₀ : ¬(3∣s ∧ 3∣d ∧ 3∣z))
    (h : marked m e s d z U V W) (h' : marked m 1 a b c U V W) : False := by
  have ho := h.source
  have hi := h'.source
  rw [one_pow,mul_one] at hi
  obtain ⟨S,Z,A,B,G,h,hs,hz,hd⟩ := h
  obtain ⟨S',Z',A',B',G',h',hs',hz',hd'⟩ := h'
  obtain ⟨p,q,r,hq,hf⟩ := h.link hm hs hz hd
  obtain ⟨p',q',r',hq',hf'⟩ := h'.link hm hs' hz' hd'
  obtain ⟨hL,hl⟩ := integral (p:=p') (r:=r') hm hq' hi
  apply pole (p:=p) (r:=r) hm he he₃ h₀ ho hq hL hl
  have hu : U ≠ 0 := by
    intro hu
    rw [hu,mul_zero] at hd
    have hd₀ : d=0 := by exact_mod_cast (eq_zero_of_pow_eq_zero hd)
    apply pole (p:=p) (r:=r) hm he he₃ h₀ ho hq hL hl
    -- The common cover has a branch point, so both differences vanish.
    rw [hu,mul_zero] at hd'
    have hb₀ : b=0 := by exact_mod_cast (eq_zero_of_pow_eq_zero hd')
    simp [bot,hd₀,hb₀]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  apply mul_right_cancel₀ hu
  linear_combination (bot a b q':ℚ)*hf-(bot s d q:ℚ)*hf'

#print axioms scalar
#print axioms chart.link
#print axioms marked.rigid

end ThreeCubesResearch.GRConic
