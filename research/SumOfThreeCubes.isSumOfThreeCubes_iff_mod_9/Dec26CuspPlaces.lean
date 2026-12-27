import Dec26CuspLocal

/-! Necessary local conditions for the equation with right side −1. -/
namespace ThreeCubesResearch.CuspIndex

def Nine (n s : ZMod 9) : Prop :=
  n-s^3=1 ∨ n-s^3= -1 ∨ n-7*s^3=1 ∨ n-7*s^3= -1

def Places (n s v : ℤ) : Prop :=
  IsCoprime (s^3-4*n) (6*s*v) ∧ Nine n s ∧
  ∀ p : ℕ, p.Prime → 5≤p → (p:ℤ) ∣ s → ∃ z : ZMod p, z^3=n

def IntegralAtAll (n s v : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ k w : ℤ_[p],
    cubicValue (s:ℤ_[p]) (s^3-4*n) v k w= -1

variable {n s v : ℤ}

theorem finite_projection (h : IntegralAtAll n s v) (p : ℕ) [Fact p.Prime] :
    ∃ k w : ZMod p, cubicValue (s:ZMod p) (s^3-4*n) v k w= -1 := by
  obtain ⟨k,w,e⟩ := h p
  refine ⟨PadicInt.toZMod k,PadicInt.toZMod w,?_⟩
  simpa [cubicValue,map_ofNat] using congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) e

theorem needed_coprime (h : IntegralAtAll n s v) :
    IsCoprime (s^3-4*n) (6*s*v) := by
  by_contra bad
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (mt Int.isCoprime_iff_gcd_eq_one.mpr bad)
  let _ : Fact p.Prime := ⟨hp⟩
  have hg : (p:ℤ) ∣ ((s^3-4*n).gcd (6*s*v):ℤ) := by exact_mod_cast hd
  have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hg.trans (Int.gcd_dvd_left _ _))
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hg.trans (Int.gcd_dvd_right _ _))
  push_cast at hf hv
  obtain ⟨k,w,e⟩ := finite_projection h p
  rw [value_expand,hf] at e
  exact one_ne_zero (show (1:ZMod p)=0 by
    linear_combination e+6*s*(v:ZMod p)^2*(w-k*v)*hv)

private theorem nine_of_eq {n s z d : ZMod 9}
    (he : 3*s*d^2+4*z^3= -(s^3-4*n)) (hu : 3*(s^3-4*n)≠0) :
    Nine n s := by
  have a : s^3+3*s*d^2=s^3 ∨ s^3+3*s*d^2=4*s^3 :=
    (by decide : ∀ x y : ZMod 9, x^3+3*x*y^2=x^3 ∨ x^3+3*x*y^2=4*x^3) s d
  have b : z^3=1 ∨ z^3= -1 := by
    have h : z^3≠0 := by
      intro w
      apply hu
      have h9 : (9:ZMod 9)=0 := by decide
      linear_combination 3*he-12*w-s*d^2*h9
    exact (by decide : ∀ t : ZMod 9, t^3≠0 → t^3=1 ∨ t^3= -1) z h
  have h9 : (9:ZMod 9)=0 := by decide
  have hn : n=7*(s^3+3*s*d^2)+z^3 := by
    linear_combination -7*he-(3*n-3*z^3)*h9
  unfold Nine
  rcases a with ha|ha <;> rw [ha] at hn
  · exact Or.inr (Or.inr (by rw [hn,add_sub_cancel_left]; exact b))
  · have hh : n-s^3=z^3 := by
      linear_combination hn+3*s^3*h9
    exact Or.imp (fun h => hh.trans h) (fun h => Or.inl (hh.trans h)) b

theorem needed_nine (h : IntegralAtAll n s v) : Nine n s := by
  obtain ⟨a,b,e⟩ := (needed_coprime h).of_mul_right_left.of_mul_right_left
  have ha := congrArg (Int.castRingHom (ZMod 9)) e
  simp only [map_mul,map_add,map_one,Int.coe_castRingHom] at ha
  push_cast at ha
  have hu : 3*((s:ZMod 9)^3-4*n)≠0 := by
    intro h0
    have h9 : (9:ZMod 9)=0 := by decide
    exact (by decide : (3:ZMod 9)≠0) (by
      linear_combination -3*ha+(a:ZMod 9)*h0+2*b*h9)
  obtain ⟨k,w,he⟩ := h 3
  let f : ℤ_[3] →+* ZMod 9 := PadicInt.toZModPow 2
  let F := (s:ZMod 9)^3-4*n
  have hh : cubicValue (s:ZMod 9) F v (f k) (f w)= -1 := by
    simpa [cubicValue,F,map_ofNat] using congrArg f he
  let z := F*f k-3*(s:ZMod 9)*(v:ZMod 9)^2
  let d := -F*f w-2*(v:ZMod 9)*z
  have hv : F*cubicValue (s:ZMod 9) F v (f k) (f w)=3*s*d^2+4*z^3 :=
    multiply_value rfl rfl
  rw [hh,mul_neg_one] at hv
  exact nine_of_eq hv.symm hu

theorem necessary (h : IntegralAtAll n s v) : Places n s v := by
  refine ⟨needed_coprime h,needed_nine h,?_⟩
  intro p hp h5 hs
  let _ : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hs
  obtain ⟨k,w,e⟩ := finite_projection h p
  let F := (s:ZMod p)^3-4*n
  let z := F*k-3*(s:ZMod p)*(v:ZMod p)^2
  let d := -F*w-2*(v:ZMod p)*z
  have hv : F*cubicValue (s:ZMod p) F v k w=3*s*d^2+4*z^3 :=
    multiply_value rfl rfl
  unfold F at hv
  rw [e,he] at hv
  have hn : (4:ZMod p)≠0 := by
    intro h0
    have hd : p ∣ 4 := (CharP.cast_eq_zero_iff (ZMod p) p 4).mp (by simpa using h0)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) h5) hd
  exact ⟨z,mul_left_cancel₀ hn (by linear_combination -hv)⟩

#print axioms necessary

end ThreeCubesResearch.CuspIndex
