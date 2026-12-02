import InertResidualDescent
import JoinedResidualSieve

/-! At target 114 no positive cube-free residual coefficient can be supported
on a single prime congruent to 2 modulo 3, independently of all heights. -/

namespace ThreeCubesResearch.InertResidual114
open CubeFreeResidual

private theorem divide_common {m : ℕ} (free : CubeFree m) {a b u : ℤ}
    (cop : ¬IsCoprime a b) (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u)
    (eq : a^3+b^3=(m:ℤ)*u^3) :
    ∃ x y h : ℤ, ¬3∣x ∧ ¬3∣y ∧ ¬3∣h ∧ x^3+y^3=(m:ℤ)*h^3 ∧ h.natAbs<u.natAbs ∧
      ∃ q : ℤ, a=q*x ∧ b=q*y ∧ u=q*h := by
  have gcdne : a.gcd b≠1 := fun h => cop (Int.isCoprime_iff_gcd_eq_one.mpr h)
  obtain ⟨q,qp,dv⟩ := Nat.exists_prime_and_dvd gcdne
  have dg : (q:ℤ)∣(a.gcd b:ℤ) := by exact_mod_cast dv
  obtain ⟨x,hx⟩ := dvd_trans dg (Int.gcd_dvd_left a b)
  obtain ⟨y,hy⟩ := dvd_trans dg (Int.gcd_dvd_right a b)
  have qu : (q:ℤ)∣u := by
    by_contra nu
    have co := (Nat.prime_iff_prime_int.mp qp).coprime_iff_not_dvd.2 nu
    have d : (q:ℤ)^3∣(m:ℤ)*u^3 := ⟨x^3+y^3,by rw [hx,hy] at eq;linear_combination -eq⟩
    have dd := (co.pow_left (m:=3)).pow_right (n:=3) |>.dvd_of_dvd_mul_right d
    exact free q qp (by exact_mod_cast dd)
  obtain ⟨h,hh⟩ := qu
  have xn : ¬3∣x := fun d => am (hx ▸ dvd_mul_of_dvd_right d _)
  have yn : ¬3∣y := fun d => bm (hy ▸ dvd_mul_of_dvd_right d _)
  have hn : ¬3∣h := fun d => um (hh ▸ dvd_mul_of_dvd_right d _)
  refine ⟨x,y,h,xn,yn,hn,?_,?_,q,hx,hy,hh⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 (show (q:ℤ)≠0 by exact_mod_cast qp.ne_zero))
    rw [hx,hy,hh] at eq; linear_combination eq
  · rw [hh,Int.natAbs_mul,Int.natAbs_natCast]
    have pos := Int.natAbs_pos.mpr (show h≠0 from fun e => hn (e ▸ dvd_zero _))
    simpa using Nat.mul_lt_mul_of_pos_right qp.one_lt pos

theorem primitive {m : ℕ} (free : CubeFree m) {a b u : ℤ}
    (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u) (eq : a^3+b^3=(m:ℤ)*u^3) :
    ∃ g x y h : ℤ, a=g*x ∧ b=g*y ∧ u=g*h ∧ IsCoprime x y ∧ ¬3∣x ∧ ¬3∣y ∧ ¬3∣h ∧
      x^3+y^3=(m:ℤ)*h^3 := by
  generalize N : u.natAbs=n at *
  induction n using Nat.strong_induction_on generalizing a b u with
  | h n ih =>
    by_cases cop : IsCoprime a b
    · exact ⟨1,a,b,u,by simp,by simp,by simp,cop,am,bm,um,eq⟩
    obtain ⟨x,y,h,xx,yy,hh,E,B,q,ax,by',uh⟩ := divide_common free cop am bm um eq
    obtain ⟨g,X,Y,H,gx,gy,gh,C,U,V,W,F⟩ := ih _ (B.trans_eq N) xx yy hh E rfl
    exact ⟨q*g,X,Y,H,by rw [ax,gx];ring,by rw [by',gy];ring,by rw [uh,gh];ring,C,U,V,W,F⟩

theorem no_three_units {p e : ℕ} (hp : p.Prime) (pm : p%3=2)
    (big : 2<(p:ℤ)^e) (free : CubeFree (p^e)) (a b u : ℤ)
    (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u) : a^3+b^3≠(p:ℤ)^e*u^3 := by
  intro eq
  generalize N : u.natAbs=n at *
  induction n using Nat.strong_induction_on generalizing a b u with
  | h n ih =>
    by_cases cop : IsCoprime a b
    · obtain ⟨x,y,h,_,xx,yy,hh,E,B⟩ := InertResidualDescent.smaller hp pm big cop am bm um eq
      exact ih _ (B.trans_eq N) x y h xx yy hh E rfl
    · have E : a^3+b^3=((p^e:ℕ):ℤ)*u^3 := by simpa using eq
      obtain ⟨x,y,h,xx,yy,hh,E',B,_⟩ := divide_common free cop am bm um E
      exact ih _ (B.trans_eq N) x y h xx yy hh (by simpa using E') rfl

theorem units114 {m : ℕ} {x y z u : ℤ} (rep : x^3+y^3+z^3=114)
    (thue : z^3+(m:ℤ)*u^3=114) : ¬3∣x ∧ ¬3∣y ∧ ¬3∣u := by
  have eq : (x:ZMod 9)^3+y^3+z^3=114 := by exact_mod_cast congrArg (fun v:ℤ => (v:ZMod 9)) rep
  have tbl : ∀ x y z : ZMod 9, x^3+y^3+z^3=114 → x^3=8 ∧ y^3=8 ∧ z^3=8 := by decide +kernel
  obtain ⟨hx,hy,hz⟩ := tbl _ _ _ eq
  have zero (v : ℤ) (dv : (3:ℤ)∣v) : (v:ZMod 9)^3=0 := by
    obtain ⟨q,rfl⟩ := dv; push_cast; rw [mul_pow,show (3:ZMod 9)^3=0 by decide,zero_mul]
  refine ⟨fun d => ?_,fun d => ?_,fun d => ?_⟩
  · rw [zero _ d] at hx; exact (by decide : (0:ZMod 9)≠8) hx
  · rw [zero _ d] at hy; exact (by decide : (0:ZMod 9)≠8) hy
  · have E : (z:ZMod 9)^3+(m:ZMod 9)*(u:ZMod 9)^3=114 := by exact_mod_cast congrArg (fun v:ℤ => (v:ZMod 9)) thue
    rw [hz,zero _ d,mul_zero,add_zero] at E; exact (by decide : (8:ZMod 9)≠114) E

theorem no_inert_prime_power {x y z u : ℤ} {m : ℕ} (free : CubeFree m)
    (rep : x^3+y^3+z^3=114) (thue : z^3+(m:ℤ)*u^3=114)
    {p e : ℕ} (hp : p.Prime) (pm : p%3=2) : m≠p^e := by
  rintro rfl
  have size := JoinedResidualSieve.cofactor_ge_83 rep thue
  have big : 2<(p:ℤ)^e := by exact_mod_cast (show 2<p^e by omega)
  obtain ⟨xx,yy,uu⟩ := units114 rep thue
  apply no_three_units hp pm big free x y u xx yy uu
  push_cast at thue; linear_combination rep-thue

private theorem tiny : (List.range 106).all (fun m => decide (m=83) || !JoinedResidualSieve.possible m)=true := by decide +kernel

theorem cofactor_ge_106 {x y z u : ℤ} {m : ℕ} (free : CubeFree m)
    (rep : x^3+y^3+z^3=114) (thue : z^3+(m:ℤ)*u^3=114) : 106≤m := by
  by_contra! small
  have hit := List.all_eq_true.mp tiny m (List.mem_range.mpr small)
  simp [JoinedResidualSieve.necessary rep thue] at hit
  exact no_inert_prime_power free rep thue (p:=83) (e:=1) (by decide) (by decide) (by simpa using hit)

end ThreeCubesResearch.InertResidual114
