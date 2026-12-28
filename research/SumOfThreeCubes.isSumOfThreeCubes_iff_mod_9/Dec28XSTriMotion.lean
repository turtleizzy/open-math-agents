import Dec28XSTriSix

/-! An exchange in a fixed-surplus row occurs only at or above the
surplus depth, and the exchanged pair already agree to that precision. -/
namespace ThreeCubesResearch.XS.Tri.Six

theorem exchange {x y z a n : ℤ} {j r : ℕ} (hx : 2*|x|<(3:ℤ)^j)
    (hy : 2*|y|<(3:ℤ)^j) (ha : |a|≤1) (nz : a≠0) (unit : ¬3∣x+y)
    (h : (3:ℤ)^(j+(r+1))∣x^3+y^3+z^3-n)
    (k : (3:ℤ)^(j+1+(r+1))∣(x+3^j*a)^3+(y+3^j*(-a))^3+z^3-n) :
    r≤j ∧ (3:ℤ)^r∣x-y := by
  have av : |a|=1 := by have := abs_pos.mpr nz; omega
  have ua : ¬3∣a := by rw [abs_eq (by decide : (0:ℤ)≤1)] at av; omega
  have d := dvd_sub ((pow_dvd_pow (3:ℤ) (by omega : j+(r+1)≤j+1+(r+1))).trans k) h
  rw [show j+(r+1)=j+1+r by omega,pow_add _ (j+1) r] at d
  have e : (3:ℤ)^r∣x-y+3^j*a := by
    apply cancel_pow (unit_mul ua unit)
    apply (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(j+1)≠0)).mp
    convert! d using 1
    rw [pow_succ]
    ring
  have p : |(3:ℤ)^j*a|=3^j := by
    rw [abs_mul,av,mul_one,abs_of_pos (by positivity)]
  have q := abs_sub x y
  have high : r≤j := by
    by_contra! f
    have l := pow_le_pow_right₀ (by decide : (1:ℤ)≤3) (by omega : j+1≤r)
    rw [pow_succ] at l
    have eq := Exchange.divisibility e ((abs_add_le _ _).trans_lt (by omega))
    rw [show 3^j*a= -(x-y) by omega,abs_neg] at p
    omega
  exact ⟨high,by simpa using dvd_sub e (dvd_mul_of_dvd_left (pow_dvd_pow _ high) a)⟩

structure Row (x y z : Ternary) (n : ℤ) (J r : ℕ) : Prop where
  target : 27∣n+6
  start : 2≤J
  surplus : 2≤r
  xy : 9∣x.val J-y.val J
  good : ∀ j≥J, (3:ℤ)^(j+(r+1))∣x.val j^3+y.val j^3+z.val j^3-n

variable {x y z : Ternary} {j J r : ℕ} {n : ℤ}

theorem ordered (hn : 27∣n+6) (hJ : 2≤J) (hr : 2≤r)
    (g : ∀ j≥J, (3:ℤ)^(j+(r+1))∣x.val j^3+y.val j^3+z.val j^3-n) :
    Row x y z n J r ∨ Row y z x n J r ∨ Row z x y n J r := by
  have k : 27∣x.val J^3+y.val J^3+z.val J^3-n :=
    (pow_dvd_pow (3:ℤ) (by omega : 3≤J+(r+1))).trans (g J le_rfl)
  rcases (shape hn k).2.2.2.2 with u|u|u
  · exact Or.inl ⟨hn,hJ,hr,u,g⟩
  · refine Or.inr (Or.inl ⟨hn,hJ,hr,u,?_⟩)
    intro j hj
    convert! g j hj using 1
    ring
  · refine Or.inr (Or.inr ⟨hn,hJ,hr,u,?_⟩)
    intro j hj
    convert! g j hj using 1
    ring

theorem residue (x : Ternary) (hJ : 2≤J) (hj : J≤j) : 9∣x.val j-x.val J := by
  induction j,hj using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have g : (9:ℤ)∣3^i := pow_dvd_pow (3:ℤ) (by omega : 2 ≤ i)
    rw [x.next]
    have := dvd_mul_of_dvd_left g (x.step i)
    omega

theorem Row.motion (t : Row x y z n J r) (hj : J≤j) :
    y.step j= -x.step j ∧ z.step j=0 ∧
    (x.step j≠0 → r≤j ∧ (3:ℤ)^r∣x.val j-y.val j) := by
  have j2 := t.start.trans hj
  have r2 := t.surplus
  have h := t.good j hj
  have k := t.good (j+1) (by omega)
  rw [x.next,y.next,z.next] at k
  have g := step_factor j2 (by omega)
    ((pow_dvd_pow (3:ℤ) (by omega : j+(2+1)≤j+(r+1))).trans h)
    ((pow_dvd_pow (3:ℤ) (by omega : j+1+(2+1)≤j+1+(r+1))).trans k)
  obtain ⟨u,v,_,s,_⟩ := shape t.target
    (x:=x.val j) (y:=y.val j) (z:=z.val j)
    ((pow_dvd_pow (3:ℤ) (by omega : 3≤j+(r+1))).trans h)
  have p : 9∣x.val j-y.val j := by
    have := residue x t.start hj
    have := residue y t.start hj
    have := t.xy
    omega
  obtain ⟨e,f⟩ := only_pair (x.short j) (y.short j) (z.short j) u p s g
  have a : y.step j= -x.step j := by omega
  refine ⟨a,f,fun nz => exchange (x.centered j) (y.centered j) (x.short j) nz (by omega) h ?_⟩
  simpa [a,f] using k

#print axioms exchange
#print axioms ordered
#print axioms Row.motion
end ThreeCubesResearch.XS.Tri.Six
