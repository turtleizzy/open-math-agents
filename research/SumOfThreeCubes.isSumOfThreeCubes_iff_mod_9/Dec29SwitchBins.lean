import Dec29SwitchSelect

/-! A common divisor and a common size interval for eleven multipliers. -/
namespace ThreeCubesResearch.Switch

open Finset

variable {E L Y U : ℕ} {G : ℕ → ℕ}

theorem bins (e : 0< E) (y : 1< Y)
    (big : ∀ i< width E L, 0< G i ∧ G i≤ Y^L)
    (small : ∀ i< width E L, ∀ g : ℕ, E.Coprime g → g∣G i → g≤ U) :
    ∃ (j g : ℕ → ℕ) (d r : ℕ), 0< d ∧
      (∀ i≤10, j i< width E L ∧ G (j i)=d*g i ∧ 0< g i ∧ g i≤ U*Y^E ∧
        Y^r≤ G (j i) ∧ G (j i)≤ Y^r*Y) ∧
      ∀ i k, i< k → k≤10 → j i< j k := by
  classical
  obtain ⟨S,s,f⟩ := cover e y L
  choose! a ha b c eq cp bd using fun i h => f (G i) (big i h).1 (big i h).2
  let tag (i : ℕ) := (a i,Nat.log Y (G i))
  have z (i : ℕ) (h : i< width E L) : tag i∈S ×ˢ Finset.range (L+1) := by
    have l := Nat.log_mono_right (b:=Y) (big i h).2
    rw [Nat.log_pow y] at l
    exact mem_product.mpr ⟨ha i h,mem_range.mpr (Nat.lt_succ_of_le l)⟩
  obtain ⟨j,d,r,w,v⟩ := select s tag z
  let g (i : ℕ) := b (j i)*c (j i)
  have link (i : ℕ) (l : i≤10) : G (j i)=d*g i := by
    rw [eq _ (w i l).1,(Prod.mk.inj (w i l).2).1,mul_assoc]
  have dp : 0< d := Nat.pos_of_ne_zero (by
    intro u
    have h := (big (j 0) (w 0 (by decide)).1).1
    rw [link 0 (by decide),u,zero_mul] at h;omega)
  refine ⟨j,g,d,r,dp,fun i l => ?_,v⟩
  obtain ⟨t,h⟩ := w i l
  have p := (big _ t).1
  have bp : 0< g i := Nat.pos_of_ne_zero (by intro u;rw [link _ l,u,mul_zero] at p;omega)
  have k := small _ t _ (cp _ t) (by rw [eq _ t];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨t,link _ l,bp,Nat.mul_le_mul k (bd _ t),?_⟩
  have o : Nat.log Y (G (j i))=r := (Prod.mk.inj h).2
  rw [←o,←pow_succ]
  exact ⟨Nat.pow_log_le_self _ p.ne',(Nat.lt_pow_succ_log_self y _).le⟩

#print axioms bins

end ThreeCubesResearch.Switch
