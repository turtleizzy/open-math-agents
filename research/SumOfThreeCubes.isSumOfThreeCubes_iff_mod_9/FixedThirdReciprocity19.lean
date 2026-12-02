import FixedThirdCancellation

/-! The finite character obstruction for a primitive denominator-19
cancellation at 114 whose output pair sum is odd. The theorem of cubic
reciprocity is supplied separately as a hypothesis about its standard
Eisenstein character. -/

namespace ThreeCubesResearch.FixedThirdReciprocity19

private def atTwo (x y : ZMod 2) : Option (ZMod 3) :=
  if x=0 ∧ y=0 then none else if x=y then some 0 else if x=1 then some 1 else some 2

private def log19 (z : ZMod 19) : Option (ZMod 3) :=
  if z=0 then none else if z^6=1 then some 0 else if z^6=7 then some 1 else some 2

private def at19 (x y : ZMod 19) : Option (ZMod 3) := do
  let a ← log19 (-y+7*(x-y))
  let b ← log19 (-y+11*(x-y))
  return a-b

/-- The logarithm to base ζ₃, with none for the zero character.
The rational denominator of the symbol factors as 2 times 19^4. -/
def character (x y : ℤ) : Option (ZMod 3) := do
  let a ← atTwo x y
  let b ← at19 x y
  return (((x-y)/3:ℤ):ZMod 3)+a+4*b

def Reciprocity : Prop := ∀ x y z : ℤ, x^3+y^3+z^3=114*19^3 →
  character x y=none ∨ character x y=some 0

theorem obstruction (recip : Reciprocity) {x y z : ℤ} (input : x^3+y^3+z^3=114*19^3)
    (unit : ¬19∣x) (flex : 19∣x+y) (odd : ¬2∣x+y) : ¬9∣x-y := by
  have X : (x:ZMod 19)≠0 := fun h => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).1 h)
  have Y : (x:ZMod 19)+y=0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).2 flex
  have YY : (x:ZMod 2)+(y:ZMod 2)≠0 := by
    intro h
    exact odd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa using h))
  have b : at19 x y=some 0 := (by decide +kernel :
    ∀ x y : ZMod 19, x≠0 → x+y=0 → at19 x y=some 0) _ _ X Y
  have a := (by decide +kernel : ∀ x y : ZMod 2, x+y≠0 →
    atTwo x y=some 1 ∨ atTwo x y=some 2) _ _ YY
  intro h
  have q : (3:ℤ)∣(x-y)/3 := by omega
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 q
  have C := recip x y z input
  rcases a with h₁|h₂
  · simp [character,h₁,b,v] at C
  · simp [character,h₂,b,v] at C
    exact (by decide : (2:ZMod 3)≠0) C

private theorem ramified {a b w : ℤ} (rep : a^3+b^3+w^3≡6 [ZMOD 9]) : 3∣a-b ∧ ¬3∣a+b := by
  let down := ZMod.castHom (show 3∣9 by decide) (ZMod 3)
  have H : ∀ a b w : ZMod 9, a^3+b^3+w^3=6 → down (a-b)=0 ∧ down (a+b)≠0 := by decide +kernel
  have eq := (ZMod.intCast_eq_intCast_iff _ _ 9).2 rep
  obtain ⟨D,S⟩ := H (a:ZMod 9) b w (by simpa using eq)
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simpa [down] using D),?_⟩
  intro h
  apply S
  simpa [down] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h

theorem ninth_difference {d x y w a b : ℤ} (input : x^3+y^3+(19*w)^3=19^3*114)
    (sum : x+y=19^3*d) (ab : a+b=d) (out : a^3+b^3+w^3=114) : 9∣x-y := by
  obtain ⟨⟨r,R⟩,du⟩ := ramified (out ▸ (by decide : (114:ℤ)≡6 [ZMOD 9]))
  obtain ⟨⟨t,T⟩,_⟩ := ramified (input ▸ (by decide : (19^3*114:ℤ)≡6 [ZMOD 9]))
  rw [ab] at du
  have d0 : d≠0 := fun h => du (h ▸ dvd_zero _)
  have N := FixedThirdCancellation.normalized (by decide : (19:ℤ)≠0) input sum
  have P : 4*(a^3+b^3)=d^3+3*d*(a-b)^2 := by rw [←ab];ring
  have conic : 3*((a-b)^2-(x-y)^2)=(19^6-1)*d^2 := by
    apply mul_left_cancel₀ d0
    linear_combination -P+4*out+N
  rw [R,T] at conic
  have slim : r^2-t^2=1742440*d^2 := by linarith only [conic]
  have nz : (d:ZMod 3)≠0 := fun h => du ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  have eq := congrArg (fun x:ℤ=>(x:ZMod 3)) slim
  have tbl : ∀ r t d : ZMod 3, d≠0 → r^2-t^2=1742440*d^2 → t=0 := by decide +kernel
  have dt := (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 (tbl _ _ _ nz (by simpa using eq))
  omega

theorem no_odd_sum (recip : Reciprocity) {d x y w a b : ℤ} (input : x^3+y^3+(19*w)^3=19^3*114)
    (sum : x+y=19^3*d) (primitive : ¬19∣x) (odd : ¬2∣d) (ab : a+b=d) :
    a^3+b^3+w^3≠114 := by
  intro out
  have flex : (19:ℤ)∣x+y := ⟨19^2*d,by rw [sum];ring⟩
  have rep : x^3+y^3+(19*w)^3=114*19^3 := input.trans (by ring)
  have os : ¬2∣x+y := by
    rw [sum]
    intro h
    exact odd ((show IsCoprime (2:ℤ) (19^3) by decide).dvd_of_dvd_mul_left h)
  exact obstruction recip rep primitive flex os (ninth_difference input sum ab out)

end ThreeCubesResearch.FixedThirdReciprocity19
