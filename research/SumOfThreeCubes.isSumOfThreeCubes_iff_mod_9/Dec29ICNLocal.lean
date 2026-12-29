import Dec29ICNThird

/-! Simultaneous congruences on the integral coefficient and on the two parameters. -/
namespace ThreeCubesResearch.ICN

variable {n s u d x y z : ℤ} {k : ℕ}

theorem unmark {a b : ℤ} (h : (a:Mark k) = b) :
    a ≡ b [ZMOD (3:ℤ)^(k+1)] := by
  simpa using (ZMod.intCast_eq_intCast_iff a b (3^(k+1))).mp h

theorem contract {a b : ℤ} (h : 3*a ≡ 3*b [ZMOD (3:ℤ)^(k+1+1)]) :
    a ≡ b [ZMOD (3:ℤ)^(k+1)] := by
  obtain ⟨u,hu⟩ := h.dvd
  rw [pow_succ] at hu
  refine Int.modEq_iff_dvd.mpr ⟨u,?_⟩
  linarith

theorem erase_unit {a b c : ℤ} (h : a*b ≡ c*b [ZMOD (3:ℤ)^(k+1)])
    (v : ¬(3:ℤ)∣b) : a ≡ c [ZMOD (3:ℤ)^(k+1)] := by
  have cp := ((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.mpr v).pow_left (m:=k+1)
  apply Int.modEq_iff_dvd.mpr
  apply cp.dvd_of_dvd_mul_right
  rw [sub_mul]
  exact h.dvd

theorem prescribed (hn : n≠0) (w : PrimeInput (27*|n|) (k+1))
    (h : ¬(3:ℤ)∣s) (e : (3:ℤ)^(k+1)∣u^3-d*(3*u-s)*s-n) (B : ℤ) :
    ∃ T S U D, Third n T S U D ∧ B < |S| ∧
      S ≡ s [ZMOD (3:ℤ)^(k+1)] ∧ U ≡ u [ZMOD (3:ℤ)^(k+1)] ∧
      D ≡ d [ZMOD (3:ℤ)^(k+1)] := by
  obtain ⟨T,S,U,D,f,g,hT,hS⟩ := thirds hn w (x:=3*u-s) (y:=s) (by omega) (by omega) B
  have t := unmark hT
  have j := unmark hS
  have l := t.add j
  rw [f.pair,sub_add_cancel] at l
  have q := contract l
  have a := t.of_dvd (pow_dvd_pow (3:ℤ) (show k+1≤k+1+1 by omega))
  have b := j.of_dvd (pow_dvd_pow (3:ℤ) (show k+1≤k+1+1 by omega))
  refine ⟨T,S,U,D,f,g,b,q,?_⟩
  have r : n ≡ u^3-d*(3*u-s)*s [ZMOD (3:ℤ)^(k+1)] := Int.modEq_iff_dvd.mpr e
  rw [f.eq] at r
  have v : D*(T*S) ≡ d*(T*S) [ZMOD (3:ℤ)^(k+1)] := by
    have m := (q.pow 3).sub r
    rw [show U^3-(U^3-D*T*S)=D*(T*S) by ring,
      show u^3-(u^3-d*(3*u-s)*s)=d*((3*u-s)*s) by ring] at m
    exact m.trans ((Int.ModEq.refl _).mul (a.mul b).symm)
  exact erase_unit v (fun h => f.right
    (((show Prime (3:ℤ) by norm_num).dvd_or_dvd h).resolve_left f.unit))

theorem contraction (a b c e : ℤ) (j : ℕ) : ∃ u : ℤ,
    (3:ℤ)^j∣a+u+3*(b*u+c*u^2+e*u^3) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨u,r,hr⟩ := ih
    let v := u-3^j*r
    refine ⟨v,-r*(b+c*(v+u)+e*(v^2+v*u+u^2)),?_⟩
    rw [pow_succ]
    unfold v
    linear_combination hr

theorem any_z (hn : n≠0) (w : PrimeInput (27*|n|) (k+1)) (z B : ℤ) :
    ∃ T S U D, Third n T S U D ∧ B < |S| ∧ (U-3*D) ≡ z [ZMOD (3:ℤ)^(k+1)] := by
  obtain ⟨y,h⟩ := contraction (z^3-n) (3*z^2-z) (9*z-3) 9 (k+1)
  have e : (3:ℤ)^(k+1)∣(z+3*y)^3-y*(3*(z+3*y)-1)*1-n := by
    convert h using 1
    ring
  obtain ⟨T,S,U,D,f,j,_,hU,hD⟩ := prescribed hn w (by decide) e B
  refine ⟨T,S,U,D,f,j,?_⟩
  have g := hU.sub ((Int.ModEq.refl 3).mul hD)
  rw [add_sub_cancel_right] at g
  exact g

theorem mark_equation (n u r : ℤ) (h : (9:ℤ)∣u^3-2*r^3-n) (g : r^2=1)
    (k : ℕ) : ∃ s, ¬(3:ℤ)∣s ∧ (3:ℤ)^(k+1)∣u^3-(3*u-2*s)*(3*u-s)*s-n := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨v,d,hd⟩ := contraction (q-r*u^2+r^2*u) (-u^2+2*u*r-1) (3*u-2*r) (-2) (k+1)
  refine ⟨r+3*v,?_,9*d,?_⟩
  · have hr := sq_eq_one_iff.mp g
    omega
  linear_combination hq+9*hd-18*v*g

theorem norm_mark (hn : n≠0) (w : PrimeInput (27*|n|) (k+1)) (u r : ℤ)
    (h : (9:ℤ)∣u^3-2*r^3-n) (g : r^2=1) (B : ℤ) :
    ∃ T S U D, Third n T S U D ∧ B < |S| ∧
      (3*D-S)+(T-3*D) ≡ D [ZMOD (3:ℤ)^(k+1)] := by
  obtain ⟨s,c,e⟩ := mark_equation n u r h g k
  obtain ⟨T,S,U,D,f,j,hS,hU,hD⟩ := prescribed hn w c e B
  refine ⟨T,S,U,D,f,j,?_⟩
  rw [show 3*D-S+(T-3*D)=3*U-2*S by have := f.pair;omega]
  exact (((Int.ModEq.refl 3).mul hU).sub ((Int.ModEq.refl 2).mul hS)).trans hD.symm

#print axioms prescribed
#print axioms any_z
#print axioms norm_mark
end ThreeCubesResearch.ICN
