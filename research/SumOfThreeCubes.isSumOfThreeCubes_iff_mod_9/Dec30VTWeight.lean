import Dec30VTDouble

/-! Each pair of consecutive starting positions gives an exponential lower bound for the
sum of two pairwise gcds, with the same bound cubed on actual roots. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid Pell.Solution₁
set_option maxHeartbeats 2300000

namespace Double

variable {d c A C R S a x : ℤ}

theorem shared (cn : c≠0) (an : A≠0) (f : c^2*A=a*R^2) (g : c*C=R*S) :
    R.natAbs ≤ c.natAbs*Nat.gcd A.natAbs C.natAbs := by
  have p : 0<c.natAbs*Nat.gcd A.natAbs C.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr cn) (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr an))
  apply Nat.le_of_dvd p
  rw [←Nat.gcd_mul_left,←Int.natAbs_mul,←Int.natAbs_mul]
  apply Nat.dvd_gcd
  · apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [←Int.natAbs_pow,←Int.natAbs_pow,Int.natAbs_dvd_natAbs]
    exact ⟨a*A,by linear_combination A*f⟩
  exact Int.natAbs_dvd_natAbs.mpr ⟨S,g⟩

theorem recurrence (e : Pell.Solution₁ d) (j : ℕ) :
    2*e.x*(e^(j+1)).y=(e^(j+2)).y+(e^j).y := by
  simp only [pow_succ e (j+1),pow_succ e j,x_mul,y_mul]
  linear_combination (e^j).y*e.prop

theorem growth (e : Pell.Solution₁ d) (p : 0<d) (v : e.y≠0) (j : ℕ) :
    (e^j).y.natAbs≤(e^(j+1)).y.natAbs ∧ 3^j*e.y.natAbs≤(e^(j+1)).y.natAbs := by
  induction j with
  | zero => simp
  | succ j h =>
    have a : 2≤e.x.natAbs := by
      have r : 1<e.x^2 := by nlinarith [e.prop,mul_pos p (sq_pos_of_ne_zero v)]
      rcases le_or_gt 2 e.x.natAbs with i|i
      · exact i
      have y : -1≤e.x ∧ e.x≤1 := by omega
      nlinarith
    have u := Int.natAbs_add_le (e^(j+1+1)).y (e^j).y
    rw [←recurrence e j,Int.natAbs_mul,Int.natAbs_mul] at u
    change (2:ℤ).natAbs*e.x.natAbs*(e^(j+1)).y.natAbs ≤ (e^(j+1+1)).y.natAbs+(e^j).y.natAbs at u
    have t : 4*(e^(j+1)).y.natAbs≤
        (2:ℤ).natAbs*e.x.natAbs*(e^(j+1)).y.natAbs := by
      exact Nat.mul_le_mul_right _ (show 4≤(2:ℤ).natAbs*e.x.natAbs by norm_num;omega)
    rw [pow_succ (3:ℕ) j,mul_comm (3^j),mul_assoc]
    omega

theorem power (a b : ℕ) (y : 0<a) : Nat.gcd (a^3) (b^3)=(Nat.gcd a b)^3 := by
  let g := Nat.gcd a b
  let x := a/g
  let z := b/g
  have hp : 0<g := Nat.gcd_pos_of_pos_left _ y
  have hx : g*x=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hz : g*z=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have q : x.Coprime z := Nat.coprime_div_gcd_div_gcd hp
  calc
    _ = Nat.gcd ((g*x)^3) ((g*z)^3) := by rw [hx,hz]
    _ = g^3 := by rw [mul_pow,mul_pow,Nat.gcd_mul_left,(q.pow 3 3).gcd_eq_one,mul_one]

end Double

variable {n : ℤ} {P : Test} (s : Seed n P)

theorem weight (i j : ℕ) :
    let o := point s i
    let g := point s (i+2*(j+1))
    2*s.v.natAbs^2*n.natAbs*(3^j*s.V.natAbs) ≤
      o.c.natAbs*(Nat.gcd g.a.natAbs g.c.natAbs+Nat.gcd g.b.natAbs g.c.natAbs) := by
  let o := point s i
  let g := point s (i+2*(j+1))
  let e := step s^(j+1)
  let r := Double.R o.b o.c s.v e.x e.y
  let t := Double.S o.a o.c s.v e.x e.y
  obtain ⟨u,v,w,z⟩ := doubling s i (j+1)
  obtain ⟨a,b,_⟩ := g.mixed.row.nz g.mixed.dn
  have cn := (o.mixed.row.nz o.mixed.dn).2.2
  have qr := Double.shared cn a u w
  rw [mul_comm (Double.R _ _ _ _ _)] at w
  have qt := Double.shared cn b v w
  have k := Int.natAbs_add_le t (-r)
  rw [←sub_eq_add_neg,z,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_pow] at k
  have y := (Double.growth (step s) s.signs.2.1 s.vn j).2
  apply le_trans (Nat.mul_le_mul_left (2*s.v.natAbs^2*n.natAbs) y)
  rw [mul_add,add_comm (_*Nat.gcd _ _)]
  exact k.trans (Nat.add_le_add qt qr)

theorem root_weight (i j : ℕ) {x y z : ℤ}
    (a : (point s (i+2*(j+1))).a=x^3)
    (b : (point s (i+2*(j+1))).b=y^3)
    (c : (point s (i+2*(j+1))).c=z^3) :
    2*s.v.natAbs^2*n.natAbs*(3^j*s.V.natAbs) ≤
      (point s i).c.natAbs*((Nat.gcd x.natAbs z.natAbs)^3+(Nat.gcd y.natAbs z.natAbs)^3) := by
  have h := weight s i j
  let g := point s (i+2*(j+1))
  obtain ⟨u,v,_⟩ := g.mixed.row.nz g.mixed.dn
  have t : x≠0 := by intro r;apply u;unfold g;rw [a,r];decide
  have r : y≠0 := by intro r;apply v;unfold g;rw [b,r];decide
  dsimp only at h
  rw [a,b,c,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_pow,
    Double.power _ _ (Int.natAbs_pos.mpr t),Double.power _ _ (Int.natAbs_pos.mpr r)] at h
  exact h

#print axioms weight
#print axioms root_weight

end ThreeCubesResearch.VT.Index
