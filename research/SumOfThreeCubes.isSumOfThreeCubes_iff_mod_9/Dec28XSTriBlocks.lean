import Dec28XSTriSimple

/-!
Three ternary blocks of precision from two blocks of height.
After a scalar approximation along (t,1), the normal coordinate is
fixed modulo a block, then a simple tangent lift fills the high block.
-/
namespace ThreeCubesResearch.XS.Tri

theorem base_block {c m : ℤ} (unit : ¬3∣c) (seed : 9∣c-m)
    {k : ℕ} (hk : 2≤k) :
    ∃ B C : ℤ, 2*|B|<3^(k+1) ∧ ¬3∣B ∧ 3∣C-1 ∧ m=c*B^3+3^k*C := by
  have d : (9:ℤ)∣3^k := pow_dvd_pow (3:ℤ) hk
  obtain ⟨B,hB,q,hq⟩ := ramified 1 (a:=c) (n:=m-3^k) (by norm_num; omega)
    (by simpa using unit) (k+1)
  rw [pow_succ] at hq
  have e : m=c*B^3+3^k*(1-3*q) := by linear_combination -hq
  have hb : ¬3∣B := by
    intro h
    have u := dvd_mul_of_dvd_right (dvd_pow_self B (by decide : (3:ℕ)≠0)) c
    have v := h.trans u
    have w := dvd_mul_of_dvd_left (dvd_pow_self (3:ℤ) (by omega : k≠0)) (1-3*q)
    omega
  exact ⟨B,1-3*q,hB,hb,by omega,e⟩

theorem blocks_identity {n a t B C Q L v w : ℤ} (u : ℤ) (hQ : Q=3*L)
    (hn : n=(a*t^3+1)*B^3+3*Q*C)
    (hv : Q*L*v^3+Q*B*v^2+B^2*v-C=3*Q*w) :
    let l := a*t^2
    a*(t*B+Q*u)^3+(B+Q*(v-l*u))^3-n =
      3*Q^2*(L*(a-l^3)*u^3+(a*t*B+l^2*(B+Q*v))*u^2+(-l*v*(2*B+Q*v))*u+3*w) := by
  dsimp
  subst Q
  linear_combination -hn + 3*(3*L)*hv

theorem two_blocks {n a t B C : ℤ} {D : ℕ} (hd : 2≤D)
    (ha : ¬3∣a) (ht : ¬3∣t) (hb : ¬3∣B) (hc : 3∣C-1)
    (hn : n=(a*t^3+1)*B^3+3*(3:ℤ)^D*C) :
    ∃ u v : ℤ, 2*|u|<3^D ∧ 2*|v|<3^(D+1) ∧ 3∣u ∧ 3∣v-1 ∧
      (3:ℤ)^(3*D+1)∣a*(t*B+3^D*u)^3+(B+3^D*(v-a*t^2*u))^3-n := by
  let Q : ℤ := 3^D
  let L : ℤ := 3^(D-1)
  let l : ℤ := a*t^2
  have q : Q=3*L := by
    unfold Q L
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤D)]
  have dq : 3∣Q := ⟨L,q⟩
  have nr : 3∣Q*L*1^3+Q*B*1^2+B^2*1+(-C) := by
    have p := unit_sq hb
    have := dvd_mul_of_dvd_left dq L
    have := dvd_mul_of_dvd_left dq B
    norm_num
    omega
  have nz : ¬(3:ℤ)∣2*(Q*B)*1+B^2 := by
    have p := unit_sq hb
    have := dvd_mul_of_dvd_left dq B
    norm_num
    omega
  obtain ⟨v,pv,rv,dv⟩ := simple 1 (a:=Q*L) (b:=Q*B) (c:=B^2) (d:= -C)
    nr nz (k:=D+1) (by omega)
  rw [pow_succ',←sub_eq_add_neg] at dv
  obtain ⟨w,hw⟩ := dv
  have nl : ¬3∣l := unit_mul ha (by rw [sq]; exact unit_mul ht ht)
  have nt : ¬(3:ℤ)∣-l*v*(2*B+Q*v) := by
    have := dvd_mul_of_dvd_left dq v
    exact unit_mul (unit_mul (by omega) (by omega)) (by omega)
  obtain ⟨u,pu,ru,du⟩ := simple 0 (a:=L*(a-l^3)) (b:=a*t*B+l^2*(B+Q*v))
    (c:= -l*v*(2*B+Q*v)) (d:=3*w) (by simp) (by simpa using nt) (k:=D) (by omega)
  refine ⟨u,v,pu,pv,by simpa using ru,rv,?_⟩
  rw [blocks_identity u q hn hw]
  rw [show 3*D+1=1+2*D+D by omega,pow_add,pow_add,pow_one,Nat.mul_comm 2 D,pow_mul]
  exact mul_dvd_mul_left _ du

#print axioms base_block
#print axioms two_blocks
end ThreeCubesResearch.XS.Tri
