import Dec26FixedCyclo

/-! Adjusting the character of the step size by a cyclotomic unit,
or by dividing out a cube supported over three. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

variable {R : Type*} [CommRing R] [IsDomain R]

def Adjustment (D : Test R) (a : R) :=
  ∃ k : R, IsUnit k ∧ (red 3 k)^2=1 ∧ D.χ (a*k^2)=0

private theorem by_unit {D : Test R} {a u : R} (ha : a ≠ 0)
    (hu : IsUnit u) (hr : red 3 u=1) (hχ : D.χ u ≠ 0) : Adjustment D a := by
  have hsq (k : R) (hk : IsUnit k) : D.χ (k^2) = D.χ k+D.χ k := by
    rw [pow_two]
    exact D.mul _ _ (hk.mul hk).ne_zero
  have table : ∀ a b : ZMod 3, b ≠ 0 →
      a=0 ∨ a+(b+b)=0 ∨ a+((b+b)+(b+b))=0 := by decide
  rcases table (D.χ a) (D.χ u) hχ with e|e|e
  · exact ⟨1,isUnit_one,by simp, by simpa⟩
  · refine ⟨u,hu,by simp [hr],?_⟩
    rw [D.mul _ _ (mul_ne_zero ha (hu.pow 2).ne_zero),hsq _ hu,e]
  · refine ⟨u^2,hu.pow _,by simp [hr],?_⟩
    rw [D.mul _ _ (mul_ne_zero ha ((hu.pow 2).pow 2).ne_zero),hsq _ (hu.pow _),hsq _ hu,e]

variable {K : Type*} [Field K] {σ : K ≃+* K}

private theorem divide {a b u : fixed σ}
    (h : a^3=b^3*u) (hb : b ≠ 0) (hu : IsUnit u) :
    ∃ k : fixed σ, IsUnit k ∧ k*b=a ∧ k^3=u := by
  have e : (b:K) ≠ 0 := fun he => hb (Subtype.ext he)
  have hc : ((a:K)/b)^3=(u:K) := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ e),mul_comm]
    exact congrArg (fun r : fixed σ => (r:K)) h
  let k : fixed σ := ⟨(a:K)/b,IsIntegral.of_pow (by decide : 0<3)
    (hc.symm ▸ integral u),by rw [map_div₀,invariant,invariant]⟩
  have hk : k^3=u := Subtype.ext hc
  exact ⟨k,(isUnit_pow_iff (by decide : 3 ≠ 0)).mp (hk.symm ▸ hu),
    Subtype.ext (div_mul_cancel₀ _ e),hk⟩

variable [CharZero K]

private theorem by_generator (D : Test (fixed σ)) {a e W p : fixed σ} {j : ℕ}
    (ha : a^3=3^j*e) (he : IsUnit e) (her : (red 3 e)^2=1)
    (hp : p^18=3*W) (hW : IsUnit W) (hwr : (red 3 W)^2=1) :
    Adjustment D a := by
  let t := p^(2*j)
  have ht : (t^3)^3=3^j*W^j := by
    unfold t
    rw [←pow_mul,←pow_mul,show 2*j*(3*3)=18*j by ring,pow_mul,hp,mul_pow]
  have h0 : t^3 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 3 ≠ 0)] at ht
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (3:fixed σ) ≠ 0))
      (hW.pow j).ne_zero) ht.symm
  obtain ⟨d,hd⟩ := (hW.pow j).exists_right_inv
  have hd' := isUnit_of_mul_isUnit_right (hd.symm ▸ isUnit_one : IsUnit (W^j*d))
  have hr : (red 3 d)^2=1 := by
    have hm := congrArg (fun x => (red 3 x)^2) hd
    simp only [map_mul,map_pow,map_one,mul_pow,one_pow] at hm
    rwa [←pow_mul,mul_comm j,pow_mul,hwr,one_pow,one_mul] at hm
  have H : a^3=(t^3)^3*(e*d) := by
    rw [ha,ht]
    linear_combination -3^j*e*hd
  obtain ⟨k,hk,eq,hc⟩ := divide H h0 (he.mul hd')
  refine ⟨k,hk,?_,(D.detects _).mpr ⟨k*t,?_⟩⟩
  · rw [←map_pow]
    apply red_cube_one
    rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,hc,map_pow,map_mul,
        mul_pow,her,hr,one_mul]
  · rw [←eq]
    ring

theorem adjust {n : ℤ} {w s c : fixed σ} (D : Test (fixed σ)) (hw : w^2+w+1=0)
    (S : Seed n s c) : Adjustment D (-3*s) := by
  obtain ⟨j,e,he,hs,hr⟩ := S.factor
  have ha : (-3*s)^3=3^(3+j)*(-e) := by rw [mul_pow,hs,pow_add]; ring
  have h0 : -3*s ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 3 ≠ 0)] at ha
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (3:fixed σ) ≠ 0))
      he.neg.ne_zero) ha.symm
  have hwr : red 3 w=1 := red_cube_one (by rw [cube_of_third hw,map_one])
  have hwu : IsUnit w :=
    (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (by rw [cube_of_third hw]; exact isUnit_one)
  by_cases e₁ : D.χ w=0
  · obtain ⟨v,hv⟩ := (D.detects _).mp e₁
    have hvr : red 3 v=1 := red_cube_one (by rw [hv,hwr])
    have hvu : IsUnit v := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (hv.symm ▸ hwu)
    by_cases e₂ : D.χ v=0
    · obtain ⟨z,hz⟩ := (D.detects _).mp e₂
      obtain ⟨W,hW,hrW,hp⟩ := generator hw hv hz
      exact by_generator D ha he.neg (by rw [map_neg,neg_sq,hr]) hp hW hrW
    exact by_unit h0 hvu hvr e₂
  exact by_unit h0 hwu hwr e₁

end ThreeCubesResearch.Fixed
