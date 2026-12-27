import Dec27MxSupport

/-! Elementary lifting for the three-adic total with two signed unit norms. -/
namespace ThreeCubesResearch.Unscaled
open GUCone.Approx

variable {F : ℤ → ℤ} {p x y n a b s : ℤ}

theorem lift (a D : ℤ) (hD : IsCoprime p D)
    (ha : p ∣ F a)
    (step : ∀ z m t : ℤ, z ≡ a [ZMOD p] → p ∣ m →
      F (z+m*t) ≡ F z+m*t*D [ZMOD m*p]) (k : ℕ) :
    ∃ z : ℤ, z ≡ a [ZMOD p] ∧ p^k ∣ F z := by
  suffices ∀ i : ℕ, ∃ z : ℤ, z ≡ a [ZMOD p] ∧ p^(i+1) ∣ F z by
    obtain ⟨z,hz,e⟩ := this k
    exact ⟨z,hz,(dvd_mul_right _ p).trans (pow_succ p k ▸ e)⟩
  intro i
  induction i with
  | zero => exact ⟨a,Int.ModEq.refl _,by simpa using ha⟩
  | succ i ih =>
    obtain ⟨z,hz,u,hu⟩ := ih
    obtain ⟨v,w,hw⟩ := hD
    have hm : p ∣ p^(i+1) := dvd_pow_self _ (Nat.succ_ne_zero i)
    refine ⟨z+p^(i+1)*(-w*u),?_,?_⟩
    · refine Int.ModEq.trans ?_ hz
      exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr (dvd_mul_of_dvd_left hm (-w*u)))
    · rw [pow_succ p (i+1)]
      apply (step z _ _ hz hm).dvd_iff.mpr
      exact ⟨v*u,by rw [hu];linear_combination -p^(i+1)*u*hw⟩

def val {R : Type*} [CommRing R] (z x y : R) := z^3-6*x*y*z+3*x*y*(x+y)

theorem val_congr {m X Y : ℤ} (hs : a ≡ b [ZMOD m]) (hx : x ≡ X [ZMOD m])
    (hy : y ≡ Y [ZMOD m]) : val a x y ≡ val b X Y [ZMOD m] :=
  ((hs.pow 3).sub ((((hx.mul_left 6).mul hy).mul hs))).add
    (((hx.mul_left 3).mul hy).mul (hx.add hy))

def sign (x : ℤ) : Prop := x=1 ∨ x= -1

theorem sign.unit (h : sign x) (m : ℤ) : IsCoprime m x := by
  exact ⟨0,x,by rcases h with rfl|rfl <;> ring⟩

theorem sign.cube (h : sign x) : x^3=x := by rcases h with rfl|rfl <;> decide

private theorem initial (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ a x y : ℤ, sign x ∧ sign y ∧ (9∣n → x+y=0) ∧ a ≡ n [ZMOD 3] ∧
      IsCoprime 3 (a^2-2*x*y) ∧ 9 ∣ val a x y - n := by
  have cases : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=3 ∨ n%9=6 ∨ n%9=7 ∨ n%9=8 := by omega
  rcases cases with h|h|h|h|h|h|h
  · refine ⟨0,1,-1,Or.inl rfl,Or.inr rfl,by intro;decide,?_,⟨1,-1,by decide⟩,?_⟩ <;>
      simp only [Int.ModEq,val] <;> norm_num <;> omega
  · refine ⟨1,1,1,Or.inl rfl,Or.inl rfl,by omega,?_,⟨0,-1,by decide⟩,?_⟩ <;>
      simp only [Int.ModEq,val] <;> norm_num <;> omega
  · refine ⟨-1,1,1,Or.inl rfl,Or.inl rfl,by omega,?_,⟨0,-1,by decide⟩,?_⟩ <;>
      simp only [Int.ModEq,val] <;> norm_num <;> omega
  · refine ⟨0,-1,-1,Or.inr rfl,Or.inr rfl,by omega,?_,⟨1,1,by decide⟩,?_⟩ <;>
      simp only [Int.ModEq,val] <;> norm_num <;> omega
  · refine ⟨0,1,1,Or.inl rfl,Or.inl rfl,by omega,?_,⟨1,1,by decide⟩,?_⟩ <;>
      simp only [Int.ModEq,val] <;> norm_num <;> omega
  · refine ⟨1,-1,-1,Or.inr rfl,Or.inr rfl,by omega,?_,⟨0,-1,by decide⟩,?_⟩ <;>
      simp only [Int.ModEq,val] <;> norm_num <;> omega
  · refine ⟨-1,-1,-1,Or.inr rfl,Or.inr rfl,by omega,?_,⟨0,-1,by decide⟩,?_⟩ <;>
      simp only [Int.ModEq,val] <;> norm_num <;> omega

theorem at_three (h4 : n%9≠4) (h5 : n%9≠5) (k : ℕ) :
    ∃ s x y : ℤ, sign x ∧ sign y ∧ (9∣n → x+y=0) ∧ s ≡ n [ZMOD 3] ∧
      val s x y ≡ n [ZMOD 3^k] := by
  obtain ⟨a,x,y,hx,hy,h9,ha,hd,b,hb⟩ := initial h4 h5
  let G (z : ℤ) := b+(a^2-2*x*y)*z+3*a*z^2+3*z^3
  have hs : IsCoprime 3 (a^2-2*x*y) := hd
  obtain ⟨v,w,hw⟩ := hd
  have base : 3 ∣ G (-w*b) := by
    refine ⟨v*b+a*(-w*b)^2+(-w*b)^3,?_⟩
    unfold G
    linear_combination -b*hw
  have step (z m t : ℤ) (_ : z ≡ -w*b [ZMOD 3]) (_ : 3 ∣ m) :
      G (z+m*t) ≡ G z+m*t*(a^2-2*x*y) [ZMOD m*3] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-t*(a*(2*z+m*t)+3*z^2+3*z*m*t+(m*t)^2),by unfold G;ring⟩
  obtain ⟨z,_,u,hu⟩ := lift _ _ hs base step k
  refine ⟨a+3*z,x,y,hx,hy,h9,(Int.modEq_iff_dvd.mpr ⟨-z,by ring⟩).trans ha,?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-9*u,?_⟩
  unfold G at hu
  unfold val at *
  linear_combination -hb-9*hu

#print axioms at_three
end ThreeCubesResearch.Unscaled
