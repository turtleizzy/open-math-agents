import Dec31ACRead

/-! A rational center with a common denominator and a prescribed reduction at the square root of the modulus. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

structure Center (R n : ℤ) (s : ℕ) (X A : Vec) (D : ℤ) : Prop where
  nz : D ≠ 0
  den : Cost R 300 D
  nums : Bnd R 300 A
  eqn : cube A = n*D^3
  close : ∀ i, (s:ℤ) ∣ A i - D*X i

structure Precision (m s : ℕ) : Prop where
  le : s ≤ m
  dvd : s ∣ m
  drop : ∀ x : ℤ, (m:ℤ) ∣ x^2 → (s:ℤ) ∣ x

theorem Precision.square (s : ℕ) : Precision (s^2) s := by
  refine ⟨by nlinarith, dvd_pow_self s (by decide), fun x t => ?_⟩
  rw [Nat.cast_pow] at t
  exact (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp t

theorem Precision.of_squarefree (f : Squarefree (s:ℤ)) : Precision s s :=
  ⟨le_rfl,dvd_refl _,fun _ t => (f.dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp t⟩

theorem Read.drop (r : Read R n P i u v) (f : Fit n P m X) (d : Precision m s) :
    (s:ℤ) ∣ u-v*X i := d.drop _ (r.error _ _ f)

theorem Bnd.cube_size (h : 2 ≤ R) (p : Bnd R k V) :
    Cost R (k*3+2) (Stride.cube V) := by
  have e (j : Fin 3) := (p j).pow 3
  exact (((e 0).plus (e 1) h).plus (e 2) h).raise h (by omega)

theorem on_level (h : 2 ≤ R) (e : Cost R 1 n) (f : (s:ℤ) ∣ cube X-n)
    (l : R^903 < (s:ℤ)) (da : Cost R 300 D) (p : Bnd R 300 A)
    (g : ∀ i, (s:ℤ) ∣ A i - D*X i) : cube A = n*D^3 := by
  have v : (s:ℤ) ∣ cube A - cube (D • X) := cube_congr g
  rw [Stride.cube_scale] at v
  have b : Cost R 903 (cube A - n*D^3) := (p.cube_size h).minus (e.mul (da.pow 3)) h
  apply sub_eq_zero.mp
  apply zero_of_small_dvd _ (lt_of_le_of_lt b l)
  convert dvd_add v (dvd_mul_of_dvd_left f (D^3)) using 1 <;> try rfl
  ring

theorem Small.center (h : Small R n P) (hn : ¬ Represented n) (l : R^903 < (s:ℤ))
    (f : Fit n P m X) (pr : Precision m s) : ∃ A D, Center R n s X A D := by
  have hR : 1 ≤ R := by have := h.big;omega
  have hl : R^100 < (m:ℤ) :=
    ((pow_le_pow_right₀ hR (by decide : 100 ≤ (903:ℕ))).trans_lt l).trans_le
      (Int.ofNat_le.mpr pr.le)
  have w : Large R n P := ⟨h,_,_,hl,f⟩
  obtain ⟨u,v,r⟩ := w.read hn 0
  obtain ⟨a,b,t⟩ := w.read hn 1
  obtain ⟨c,d,g⟩ := w.read hn 2
  let D := v*b*d
  let A : Vec := ![u*b*d,a*v*d,c*v*b]
  have vd : D ≠ 0 := mul_ne_zero (mul_ne_zero r.nz t.nz) g.nz
  have cd : Cost R 300 D := (r.bot.mul t.bot).mul g.bot
  have ca : Bnd R 300 A := by
    intro i
    fin_cases i
    · exact (r.top.mul t.bot).mul g.bot
    · exact (t.top.mul r.bot).mul g.bot
    · exact (g.top.mul r.bot).mul t.bot
  have e : ∀ i, (s:ℤ) ∣ A i - D*X i := by
    intro i
    fin_cases i
    · convert dvd_mul_of_dvd_left (r.drop f pr) (b*d) using 1 <;> try rfl
      simp [A,D];ring
    · convert dvd_mul_of_dvd_left (t.drop f pr) (v*d) using 1 <;> try rfl
      simp [A,D];ring
    · convert dvd_mul_of_dvd_left (g.drop f pr) (v*b) using 1 <;> try rfl
      simp [A,D];ring
  have l₀ : (s:ℤ) ∣ cube X-n := (Int.natCast_dvd_natCast.mpr pr.dvd).trans f.level
  exact ⟨A,D,vd,cd,ca,on_level h.two h.level l₀ l cd ca e,e⟩

#print axioms Small.center

end
end ThreeCubesResearch.AC
