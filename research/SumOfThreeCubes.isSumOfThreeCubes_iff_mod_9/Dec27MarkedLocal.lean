import Dec27MarkedField

/-! Congruence seeds for a square error divisible by a prescribed modulus. -/
namespace ThreeCubesResearch.MarkedShift
open GUCone.Approx CubicReturn.Line

def Loc (n m : ℤ) : Prop :=
  ∃ g t c a : ℤ, IsCoprime m g ∧ n ≡ t^3+g*c [ZMOD m] ∧
    c^2 ≡ 4*g+9*a^2*t^2 [ZMOD m] ∧ ∃ s : ℤ, s*t ≡ 6 [ZMOD m]

def Can (n m : ℤ) : Prop :=
  9∣m → n%9≠0 ∧ n%9≠4 ∧ n%9≠5

variable {n m p t u v a : ℤ}

private theorem split_seed (hg : IsCoprime m (u*v))
    (hn : m ∣ t^3+u*v*(u+v)-n) (ha : m ∣ u-v-3*a*t) (ht : ∃ s : ℤ, s*t ≡ 6 [ZMOD m]) : Loc n m := by
  have h : 3*a*t ≡ u-v [ZMOD m] := Int.modEq_iff_dvd.mpr ha
  refine ⟨u*v,t,u+v,a,hg,Int.modEq_iff_dvd.mpr hn,?_,ht⟩
  convert ((h.symm.pow 2).add_left (4*u*v)) using 1 <;> ring

theorem solve_linear (h : IsCoprime m p) (b : ℤ) : ∃ a : ℤ, m∣b-a*p := by
  obtain ⟨x,y,hxy⟩ := h
  exact ⟨b*y,b*x,by linear_combination -b*hxy⟩

theorem loc_large {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (n : ℤ) (k : ℕ) :
    Loc n ((q:ℤ)^k) := by
  have pr : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨x,y,z,hx,hyz,he⟩ := good_field hq (n:ZMod q)
  let t : ℤ := x.val
  let u : ℤ := y.val
  let v : ℤ := z.val
  have ht : (t:ZMod q) = x := by simp [t]
  have hu : (u:ZMod q) = y := by simp [u]
  have hv : (v:ZMod q) = z := by simp [v]
  have hg : IsCoprime (q:ℤ) (u*v) := by
    apply pr.coprime_iff_not_dvd.mpr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul,hu,hv]
    exact hyz
  have h3 : (3:ZMod q) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3<q)
      ((CharP.cast_eq_zero_iff (ZMod q) q 3).mp (by simpa using e))
  let b := n-u*v*(u+v)
  have hb : (b:ZMod q) = x^3 := by
    unfold b
    push_cast
    rw [hu,hv,← he]
    ring
  have h0 : (q:ℤ)∣t^3-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht,hb,sub_self]
  let f (r : ℤ) := (t+q*r)^3-b
  have step (r s : ℤ) : ∃ j : ℤ, f (r+s)=f r+q*s*(3*t^2+q*j) :=
    ⟨3*t*(2*r+s)+q*(3*r^2+3*r*s+s^2),by unfold f; ring⟩
  have nz : ((3*t^2:ℤ):ZMod q)≠0 := by
    push_cast
    rw [ht]
    exact mul_ne_zero h3 (pow_ne_zero _ hx)
  obtain ⟨r,hr⟩ := affine_lift q q _ f nz (by simpa [f] using h0) step k
  have hc : IsCoprime (q:ℤ) (3*(t+q*r)) := by
    apply pr.coprime_iff_not_dvd.mpr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ht] using mul_ne_zero h3 hx
  obtain ⟨a,ha⟩ := solve_linear (m:=(q:ℤ)^k) hc.pow_left (u-v)
  refine split_seed (t:=t+q*r) (a:=a) hg.pow_left ?_ ?_ ?_
  · rw [show (t+q*r)^3+u*v*(u+v)-n = f r by unfold f b;ring]
    exact dvd_trans (dvd_mul_left _ _) hr
  · rwa [show 3*a*(t+q*r)=a*(3*(t+q*r)) by ring]
  · obtain ⟨s,hs⟩ := solve_linear (m:=(q:ℤ)^k) hc.of_mul_right_right.pow_left 6
    exact ⟨s,Int.modEq_iff_dvd.mpr hs⟩

theorem loc_two (n : ℤ) (k : ℕ) : Loc n (2^k) := by
  obtain ⟨t,ht,hb⟩ : ∃ t : ℤ, t∣2 ∧ 2∣n-t^3 := by
    by_cases h : 2∣n
    · exact ⟨2,dvd_refl _,by norm_num;omega⟩
    exact ⟨1,one_dvd _,by norm_num;omega⟩
  let f (r : ℤ) := (1+2*r)*(2+2*r)-(n-t^3)
  have step (r s : ℤ) : ∃ j : ℤ, f (r+s)=f r+2*s*(3+2*j) :=
    ⟨2*r+s,by unfold f;ring⟩
  have start : 2∣f 0 := by unfold f;ring_nf;omega
  obtain ⟨r,hr⟩ := affine_lift 2 2 3 f (by decide +kernel) start step k
  obtain ⟨s,hs⟩ := ht
  obtain ⟨a,ha⟩ := solve_linear (m:=2^k) (p:=3)
    (IsCoprime.pow_left (by decide : IsCoprime (2:ℤ) 3)) (-s*r)
  have hg : IsCoprime (2:ℤ) (1*(1+2*r)) := ⟨-r,1,by ring⟩
  refine split_seed (t:=t) (a:=a) hg.pow_left ?_ ?_ ?_
  · rw [show t^3+1*(1+2*r)*(1+(1+2*r))-n = f r by unfold f;ring]
    exact dvd_trans (dvd_mul_left (2^k:ℤ) 2) (by simpa only [Nat.cast_ofNat] using hr)
  · rw [show 1-(1+2*r)-3*a*t = t*(-s*r-a*3) by linear_combination -r*hs]
    exact dvd_mul_of_dvd_right ha t
  · exact ⟨3*s,by rw [show 3*s*t=6 by linear_combination -3*hs]⟩

private theorem diag_three {k : ℕ} (h : ¬ (3:ℤ)∣u) (hn : (3:ℤ)^k ∣ 2*u^3-(n-t^3))
    (ht : ∃ s : ℤ, s*t ≡ 6 [ZMOD 3^k]) :
    Loc n (3^k) := by
  have hu := (show Prime (3:ℤ) by decide).coprime_iff_not_dvd.mpr h
  refine split_seed (t:=t) (a:=0) (hu.mul_right hu).pow_left ?_ (by simp) ht
  rwa [show t^3+u*u*(u+u)-n = 2*u^3-(n-t^3) by ring]

theorem loc_three {k : ℕ} (hk : 0<k) (h : Can n (3^k)) : Loc n (3^k) := by
  by_cases key : k=1
  · subst k
    have e : (3:ℤ)∣(n-2)^3-(n-2) := by
      change ((3:ℕ):ℤ) ∣ (n-2)^3-(n-2)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      exact sub_eq_zero.mpr ((by decide +kernel : ∀ a : ZMod 3, a^3=a) _)
    refine diag_three (t:=n-2) (u:=1) (by decide) ?_ ⟨0,by rw [zero_mul,pow_one];decide⟩
    rw [pow_one,show 2*(1:ℤ)^3-(n-(n-2)^3)=(n-2)^3-(n-2) by ring]
    exact e
  have cond := h (show (3:ℤ)^2∣3^k from pow_dvd_pow _ (by omega))
  obtain ⟨t,u,ht,hu,hv,he⟩ : ∃ t u : ℤ, t∣6 ∧ ¬3∣2*u^2 ∧ ¬3∣2*u^3 ∧ 9∣2*u^3-(n-t^3) := by
    have cases : n%9=1 ∨ n%9=2 ∨ n%9=3 ∨ n%9=6 ∨ n%9=7 ∨ n%9=8 := by omega
    rcases cases with h1|h2|h3|h6|h7|h8
    · exact ⟨-1,1,by decide,by norm_num,by norm_num,by norm_num;omega⟩
    · exact ⟨3,1,by decide,by norm_num,by norm_num,by norm_num;omega⟩
    · exact ⟨1,1,by decide,by norm_num,by norm_num,by norm_num;omega⟩
    · exact ⟨-1,-1,by decide,by norm_num,by norm_num,by norm_num;omega⟩
    · exact ⟨3,-1,by decide,by norm_num,by norm_num,by norm_num;omega⟩
    · exact ⟨1,-1,by decide,by norm_num,by norm_num,by norm_num;omega⟩
  obtain ⟨w,hw⟩ := cube_three 2 _ u hu he k
  obtain ⟨s,hs⟩ := ht
  refine diag_three ?_ hw ⟨s,by rw [mul_comm,← hs]⟩
  intro ew
  apply hv
  have ev : (3:ℤ)∣2*w^3 := dvd_mul_of_dvd_right (dvd_pow ew (by decide : 3≠0)) _
  have eq3 := dvd_trans (dvd_pow_self (3:ℤ) hk.ne') hw
  omega

#print axioms loc_two
#print axioms loc_three
#print axioms loc_large
end ThreeCubesResearch.MarkedShift
