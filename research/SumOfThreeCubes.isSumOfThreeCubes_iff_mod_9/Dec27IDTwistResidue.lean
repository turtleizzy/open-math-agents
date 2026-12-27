import Dec27IDTwist
import Dec27IDPhase

/-! Residue restrictions for the integral image of a twisted norm construction. -/
namespace ThreeCubesResearch.ID.Twist

variable {N k p l r d S t u b c a : ℚ}
variable {x y z n G K : ℤ} {P : ℕ}

theorem Mark.recover (H : Mark N k p l r d S t u b c) :
    u*((S*(l/p)-3*b)^3-N*(l/p)^3)+9*N*b*k = 0 := by
  have hp := H.hp
  have hr : N*l^3 - r^3 = 3*p*b*d := by
    linear_combination -l*H.total - d*H.second + r*H.den
  have hs : S*(l/p)-3*b = r/p := by
    field_simp
    linear_combination -H.second
  rw [hs]
  field_simp
  linear_combination -u*hr - 3*p*b*H.first

/-- The parameter a rescales the rational level to an integer n. -/
def Image (n x y z : ℤ) (k a : ℚ) : Prop :=
  a ≠ 0 ∧ ∃ p l r d S t u b c : ℚ,
    Mark (n*a^3) k p l r d S t u b c ∧ equation (n*a^3) k p l r = 0 ∧
    S-b = a*x ∧ S-c = a*y ∧ S-u = a*z

theorem Image.level (h : Image n x y z k a) : x^3+y^3+z^3=n := by
  obtain ⟨ha,_,_,_,_,_,_,_,_,_,H,he,hx,hy,hz⟩ := h
  have hf := (H.representation he).1
  rw [hx,hy,hz] at hf
  have hu : ((x:ℚ)^3+y^3+z^3) = (n:ℚ) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    linear_combination hf
  exact_mod_cast hu

theorem Image.constraint (h : Image n x y z k a) (hp : P.Prime)
    (hn : padicValInt P n % 3 ≠ 0) (h3 : ¬ (P:ℤ) ∣ 3)
    (hG : ¬ (P:ℤ) ∣ G) (w : ℚ) (hk : (G:ℚ)*k = (K:ℚ)-n*w^3) :
    (P:ℤ) ∣ (x+y)*(y+z)*(x+z)*(G*(y+z)-K*(x+z)) := by
  let : Fact P.Prime := ⟨hp⟩
  have hl := h.level
  obtain ⟨ha,p,l,r,d,S,t,u,b,c,H,he,hx,hy,hz⟩ := h
  have hS : S=a*((x:ℚ)+y+z) := by linear_combination H.sum he + hx + hy + hz
  have hu : u=a*((x:ℚ)+y) := by linear_combination hS - hz
  have hb : b=a*((y:ℚ)+z) := by linear_combination hS - hx
  have hs : (x+y+z)^3=n+3*(x+y)*(y+z)*(x+z) := by linear_combination hl
  refine Residue.phase hn h3 hG hs (l/p) w ?_
  have hh := H.recover
  rw [hS,hu,hb] at hh
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 4 ha)
  linear_combination (G:ℚ)*hh - 9*a^4*n*((y:ℚ)+z)*hk

theorem Image.standard (h : Image n x y z (1-n*a^3) a) (hp : P.Prime)
    (hn : padicValInt P n % 3 ≠ 0) (h3 : ¬ (P:ℤ) ∣ 3) :
    (P:ℤ) ∣ (x+y)*(y+z)*(x+z)*(x-y) := by
  have h1 : ¬ (P:ℤ) ∣ 1 := by
    intro hu
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hu)
  have hm := h.constraint (K:=1) hp hn h3 h1 a (by norm_num)
  rw [show (1:ℤ)*(y+z)-1*(x+z) = -(x-y) by ring,mul_neg] at hm
  exact dvd_neg.mp hm

theorem Image.cubefree (h : Image n x y z (1-n*a^3) a) (hp : P.Prime)
    (hn : (P:ℤ) ∣ n) (hn' : ¬ (P:ℤ)^3 ∣ n) (h3 : ¬ (P:ℤ) ∣ 3) :
    (P:ℤ) ∣ (x+y)*(y+z)*(x+z)*(x-y) := by
  let : Fact P.Prime := ⟨hp⟩
  have h0 := (padicValInt_dvd_iff (p:=P) 1 n).mp (by simpa using hn)
  rw [padicValInt_dvd_iff] at hn'
  exact h.standard hp (by omega) h3

/-- A symmetric necessary condition, valid in every ordering. -/
theorem Image.tie (h : Image n x y z (1-n*a^3) a) (hp : P.Prime)
    (hn : padicValInt P n % 3 ≠ 0) (h3 : ¬ (P:ℤ) ∣ 3) :
    (P:ℤ) ∣ (x^2-y^2)*(y^2-z^2)*(z^2-x^2) := by
  have ht := h.standard hp hn h3
  have he : (x^2-y^2)*(y^2-z^2)*(z^2-x^2) =
      (x+y)*(y+z)*(x+z)*(x-y)*((y-z)*(z-x)) := by ring
  rw [he]
  exact dvd_mul_of_dvd_left ht _

/-- When two is a noncube, an opposite pair is forced. -/
theorem Image.opposite (h : Image n x y z (1-n*a^3) a) (hp : P.Prime)
    (hn : padicValInt P n % 3 ≠ 0) (h3 : ¬ (P:ℤ) ∣ 3)
    (h2 : ∀ w : ZMod P, w^3 ≠ 2) :
    (P:ℤ) ∣ (x+y)*(y+z)*(x+z) := by
  let : Fact P.Prime := ⟨hp⟩
  have ht := h.standard hp hn h3
  have hl := h.level
  have hpn : (P:ℤ) ∣ n := by
    by_contra h'
    rw [padicValInt.eq_zero_of_not_dvd h'] at hn
    contradiction
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ht with ht'|he
  · exact ht'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at he hpn ⊢
  replace hl := congrArg (Int.cast (R:=ZMod P)) hl
  push_cast at he hl ⊢
  rw [hpn] at hl
  rw [← sub_eq_zero.mp he] at hl ⊢
  by_cases hx : (x:ZMod P) = 0
  · simp [hx]
  exfalso
  apply h2 (-(z:ZMod P)/x)
  field_simp
  linear_combination -hl

def AnyOrder (n x y z : ℤ) (a : ℚ) : Prop :=
  let k := 1-(n:ℚ)*a^3
  Image n x y z k a ∨ Image n x z y k a ∨ Image n y x z k a ∨
    Image n y z x k a ∨ Image n z x y k a ∨ Image n z y x k a

theorem outside (t : ℤ) :
    let n := (7*t)^3-7
    1^3+(-2)^3+(7*t)^3=n ∧ ∀ a : ℚ, ¬AnyOrder n 1 (-2) (7*t) a := by
  dsimp only
  refine ⟨by ring,?_⟩
  have hn : (7:ℤ) ∣ (7*t)^3-7 := ⟨49*t^3-1,by ring⟩
  have hn' : ¬ (7:ℤ)^3 ∣ (7*t)^3-7 := by
    intro h
    have he := (dvd_sub_right (show (7:ℤ)^3 ∣ (7*t)^3 from by
      rw [mul_pow]; exact dvd_mul_right _ _)).mp h
    exact (by decide : ¬ (7:ℤ)^3 ∣ 7) he
  have hzero : ((7:ℕ):ℤ) ∣ 7*t := dvd_mul_right _ _
  have h3 : ¬ ((7:ℕ):ℤ) ∣ 3 := by decide
  intro a h
  rcases h with h|h|h|h|h|h
  all_goals
    have hbad := h.cubefree (by decide : Nat.Prime 7) hn hn' h3
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hbad hzero
    push_cast at hbad hzero
    rw [hzero] at hbad
    exact (by revert hbad; decide)

#print axioms Mark.recover
#print axioms Image.level
#print axioms Image.constraint
#print axioms Image.standard
#print axioms Image.cubefree
#print axioms Image.tie
#print axioms Image.opposite
#print axioms outside

end ThreeCubesResearch.ID.Twist
