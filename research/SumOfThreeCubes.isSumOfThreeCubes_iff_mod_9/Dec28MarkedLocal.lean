import Dec27TransferLocal

/-! Realization with only small-prime exclusions on the level and a preassigned local pair. -/
namespace ThreeCubesResearch.CubicBalance

open ResidualTransfer EisensteinResidual QuadraticAlgebra

open CRSplit.Full
variable {p P M : ℕ} {b F Y : ℤ} {T : Eis}

structure FreeInput (b Y : ℤ) (P : ℕ) : Prop where
  level : Level b
  residual : Free P (Y^3-b)
  atThree : Y ≡ b+1 [ZMOD 3]
  atB : ∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → Y ≡ 1 [ZMOD p]
  atSeven : GoodSeven b Y
  atNine : 9∣b → (Y^3-b)%27=1

theorem free_regular (w : FreeInput b Y P) (hp : p.Prime) (hl : p≤P) (ne : p≠3)
    (ht : Rel p T 1) :
    ∃ A B C E : Eis, f (T*(D b A B * D b C E)) ≡ Y^3-b [ZMOD digits p] := by
  have sol : ∃ A B C E : Eis, f (D b A B * D b C E) ≡ Y^3-b [ZMOD p] := by
    have hh : ¬3∣p := fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    by_cases sp : p%3=1
    · exact local_split hp sp (w.residual p hp hl)
        (w.atB p hp (CRSplit.split_gt hp sp)) w.atSeven
    · exact local_inert hp (by omega) b _
  obtain ⟨A,B,C,E,h⟩ := sol
  refine ⟨A,B,C,E,?_⟩
  rw [digits,if_neg ne]
  exact (ht.mul (Rel.refl _)).f.trans (by simpa using h)

theorem FreeInput.local_product (r : Range b P M) (w : FreeInput b Y P) :
    ∃ H : Eis, Made b H ∧ ∀ p : ℕ, p.Prime → p≤P → f H ≡ Y^3-b [ZMOD digits p] := by
  obtain ⟨T,ht,h3,hn,he⟩ := delta r
  have sol (p : ℕ) (hp : p.Prime) (hl : p≤P) :
      ∃ A B C E : Eis, f (T*(D b A B * D b C E)) ≡ Y^3-b [ZMOD digits p] := by
    by_cases ne : p=3
    · subst p
      exact local_three w.level w.atThree w.atNine h3 hn
    exact free_regular w hp hl ne (he p hp hl ne)
  choose! A B C E e using sol
  obtain ⟨A',ha⟩ := mix P A
  obtain ⟨B',hb⟩ := mix P B
  obtain ⟨C',hc⟩ := mix P C
  obtain ⟨E',hd⟩ := mix P E
  refine ⟨T*(D b A' B' * D b C' E'),ht.mul ((Made.diff ..).mul (.diff ..)),?_⟩
  intro p hp hl
  have x := (ha p hp hl).D (hb p hp hl) b
  have y := (hc p hp hl).D (hd p hp hl) b
  exact ((((Rel.refl T).mul (x.mul y)).of_dvd (lower p)).f).trans (e p hp hl)

theorem FreeInput.realize (r : Range b P M) (w : FreeInput b Y P) {V : Eis}
    (e : ∀ p : ℕ, p.Prime → p≤P → Rel (digits p) 1 V) :
    ∃ H : Eis, Good b P H.norm ∧ f (H*V) ≡ Y^3-b [ZMOD M] := by
  obtain ⟨T,ht,hT⟩ := w.local_product r
  have h (p : ℕ) (hp : p.Prime) (hl : p≤P) : f (T*V) ≡ Y^3-b [ZMOD digits p] := by
    apply (((Rel.refl T).mul (e p hp hl).symm).f).trans
    simpa using hT p hp hl
  obtain ⟨t,he⟩ := ninth r w.residual h
  have eq : f ((t:Eis)^3*T*V) ≡ Y^3-b [ZMOD M] := by rwa [mul_assoc,f_scalar]
  have hu := w.residual.congr r eq
  rw [f_eq,map_mul] at hu
  obtain ⟨H,hH,h'⟩ := ((Made.cube b t).mul ht).lift r
    (hu.of_dvd (dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)))
  exact ⟨H,hH,(h'.mul (Rel.refl V)).f.trans eq⟩

#print axioms FreeInput.realize

end ThreeCubesResearch.CubicBalance
