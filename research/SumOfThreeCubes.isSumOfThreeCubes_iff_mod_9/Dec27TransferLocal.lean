import Dec27TransferThree
import Dec27TransferPrecision
import Dec27CRField

/-! Turning the local equations into one globally supported factor. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

open CRSplit.Full
variable {p P M : ℕ} {b F Y : ℤ} {T : Eis}

structure Input (b Y : ℤ) (P : ℕ) : Prop where
  level : Level b
  residual : Good b P (Y^3-b)
  atThree : Y ≡ b+1 [ZMOD 3]
  atB : ∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → Y ≡ 1 [ZMOD p]
  atSeven : GoodSeven b Y
  atNine : 9∣b → (Y^3-b)%27=1

theorem local_inert (hp : p.Prime) (hi : p%3=2) (b F : ℤ) :
    ∃ A B C E : Eis, f (D b A B * D b C E) ≡ F [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have sur := (InertPrimeCancellation.cube_bijective hi).surjective
  obtain ⟨u,hu⟩ := sur (F:ZMod p)
  obtain ⟨v,hv⟩ := sur u
  let x := (v.val:ℤ)
  have he : f (D b x 0 * D b 1 0) = (x^3)^3 := by
    simp [D,f,pow_succ]
  refine ⟨x,0,1,0,?_⟩
  rw [he,←ZMod.intCast_eq_intCast_iff]
  simpa [x,hv] using (show (v^3)^3=(F:ZMod p) by rw [show v^3=u from hv];exact hu)

theorem local_regular (w : Input b Y P) (hp : p.Prime) (hl : p≤P) (ne : p≠3)
    (ht : Rel p T 1) :
    ∃ A B C E : Eis, f (T*(D b A B * D b C E)) ≡ Y^3-b [ZMOD digits p] := by
  have sol : ∃ A B C E : Eis, f (D b A B * D b C E) ≡ Y^3-b [ZMOD p] := by
    have hh : ¬3∣p := fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    by_cases sp : p%3=1
    · exact local_split hp sp (w.residual.free p hp hl)
        (w.atB p hp (CRSplit.split_gt hp sp)) w.atSeven
    · exact local_inert hp (by omega) b _
  obtain ⟨A,B,C,E,h⟩ := sol
  refine ⟨A,B,C,E,?_⟩
  rw [digits,if_neg ne]
  exact (ht.mul (Rel.refl _)).f.trans (by simpa using h)

theorem Input.local_product (r : Range b P M) (w : Input b Y P) :
    ∃ H : Eis, Made b H ∧ ∀ p : ℕ, p.Prime → p≤P → f H ≡ Y^3-b [ZMOD digits p] := by
  obtain ⟨T,ht,h3,hn,he⟩ := delta r
  have sol (p : ℕ) (hp : p.Prime) (hl : p≤P) :
      ∃ A B C E : Eis, f (T*(D b A B * D b C E)) ≡ Y^3-b [ZMOD digits p] := by
    by_cases ne : p=3
    · subst p
      exact local_three w.level w.atThree w.atNine h3 hn
    exact local_regular w hp hl ne (he p hp hl ne)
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

theorem Input.realize (r : Range b P M) (w : Input b Y P) :
    ∃ H : Eis, Good b P H.norm ∧ f H ≡ Y^3-b [ZMOD M] := by
  obtain ⟨T,ht,hT⟩ := w.local_product r
  obtain ⟨t,he⟩ := ninth r w.residual.free hT
  have eq : f ((t:Eis)^3*T) ≡ Y^3-b [ZMOD M] := by rwa [f_scalar]
  have hu := w.residual.free.congr r eq
  rw [f_eq] at hu
  obtain ⟨H,hH,h⟩ := ((Made.cube b t).mul ht).lift r (hu.of_dvd (dvd_mul_left _ _))
  exact ⟨H,hH,h.f.trans eq⟩

#print axioms Input.realize

end ThreeCubesResearch.ResidualTransfer
