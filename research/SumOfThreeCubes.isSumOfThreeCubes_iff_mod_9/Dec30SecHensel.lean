import Dec30SecClasses

/-! Keeping the excluded residue through arbitrary extra precision. -/
namespace ThreeCubesResearch.SecantMap

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
set_option maxHeartbeats 750000

theorem cast_zero (a : ℤ) : (a:F)=0 ↔ 17∣a := by
  exact ZMod.intCast_zmod_eq_zero_iff_dvd a 17

theorem prescribe {d : ℤ} (hd : (d:F)≠0) (a : ℤ) (r : F) :
    ∃ x : ℤ, (x:F)=r ∧ x≡a [ZMOD d] := by
  let t := (r-a)/d
  let u : ℤ := t.val
  have hu : (u:F)=t := by simp [u]
  refine ⟨a+d*u,?_,Int.modEq_iff_dvd.mpr ⟨-u,by ring⟩⟩
  push_cast
  rw [hu]
  unfold t
  field_simp
  ring

theorem start {d n a b c : ℤ} (hd : (d:F)≠0)
    (ha : n≡a^3+b^3+c^3 [ZMOD d])
    {r s t : F} (hn : r^3+s^3+t^3=(n:F)) :
    ∃ x y u : ℤ, (x:F)=r ∧ (y:F)=s ∧ (u:F)=t ∧ 17*d∣x^3+y^3+u^3-n := by
  obtain ⟨x,hx,px⟩ := prescribe hd a r
  obtain ⟨y,hy,py⟩ := prescribe hd b s
  obtain ⟨u,hu,pu⟩ := prescribe hd c t
  refine ⟨x,y,u,hx,hy,hu,?_⟩
  have h : IsCoprime 17 d := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd (show Nat.Prime 17 by decide)).mpr
      (fun he => hd ((cast_zero d).mpr (Int.natCast_dvd.mpr he)))
  apply h.mul_dvd
  · rw [← cast_zero]
    push_cast
    rw [hx,hy,hu,hn,sub_self]
  exact Int.modEq_iff_dvd.mp (ha.trans (((px.pow 3).add (py.pow 3)).add (pu.pow 3)).symm)

theorem step {x d v : ℤ} (hd : (d:F)=0)
    (hx : (x:F)≠0) (he : d∣x^3+v) :
    ∃ X : ℤ, (X:F)=x ∧ 17*d∣X^3+v := by
  obtain ⟨w,hw⟩ := he
  let t := -(w:F)/(3*(x:F)^2)
  let r : ℤ := t.val
  have h : 17∣w+3*x^2*r+3*x*d*r^2+d^2*r^3 := by
    rw [← cast_zero]
    push_cast
    rw [hd,show (r:F)=t by simp [r]]
    have ht : 3*(x:F)^2≠0 := mul_ne_zero (by decide +kernel) (pow_ne_zero 2 hx)
    rw [show (3:F)*x^2*t= -w by unfold t; rw [mul_div_cancel₀ _ ht]]
    ring
  obtain ⟨q,hq⟩ := h
  refine ⟨x+d*r,by push_cast;rw [hd,zero_mul,add_zero],q,?_⟩
  linear_combination hw+d*hq

theorem powers {x d v : ℤ} (hd : (d:F)=0)
    (hx : (x:F)≠0) (he : d∣x^3+v) (k : ℕ) :
    ∃ X : ℤ, (X:F)=x ∧ 17^k*d∣X^3+v := by
  induction k with
  | zero => exact ⟨x,rfl,by simpa using he⟩
  | succ k ih =>
    obtain ⟨X,hX,h⟩ := ih
    have hd' : ((17^k*d:ℤ):F)=0 := by push_cast;rw [hd,mul_zero]
    obtain ⟨Y,hY,h'⟩ := step hd' (hX.symm ▸ hx) h
    exact ⟨Y,hY.trans hX,by rw [pow_succ',mul_assoc];exact h'⟩

#print axioms start
#print axioms powers

end ThreeCubesResearch.SecantMap
