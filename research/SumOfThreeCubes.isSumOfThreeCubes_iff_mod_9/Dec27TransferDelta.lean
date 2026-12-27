import Dec27TransferMade
import Dec27TransferCRT

/-! Three ramified factors that cancel to one at the other primes. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {b u : ℤ} {P M : ℕ}

theorem third_factor (r : Range b P M) {A B U : Eis} (e : D b A B=3*U) (V : Eis) :
    ∃ T : Eis, Made b T ∧ Rel 27 T U ∧
      ∀ p : ℕ, p.Prime → p≤P → p≠3 → Rel p (3*T) (V^3) := by
  obtain ⟨A',ha⟩ := mix P (fun p => if p=3 then A else V)
  obtain ⟨B',hb⟩ := mix P (fun p => if p=3 then B else 0)
  have hl : 3≤P := by have := r.seven;omega
  have he := (ha 3 Nat.prime_three hl).D (hb 3 Nat.prime_three hl) b
  have eq : Rel (3*27) (D b A' B') (((3:ℤ):Eis)*U) := by simpa [extra,e] using he
  obtain ⟨T,ht,hr⟩ := Rel.divide (by decide : (3:ℤ)≠0) eq
  refine ⟨T,.step (Or.inr rfl) ht,hr,?_⟩
  intro p hp le ne
  have h := (ha p hp le).D (hb p hp le) b
  rw [ht,if_neg ne,if_neg ne] at h
  simpa [extra,ne,D] using h

def ramified (u : ℤ) : Eis := ⟨-1-u,-2⟩

theorem ram_eq (u : ℤ) : D (3*u) ⟨1,2⟩ 1 = 3*ramified u := by
  ext <;> simp [D,ramified,pow_succ]
  ring

theorem vanishing_eq (u : ℤ) : D (3*u) 0 1=3*((-u:ℤ):Eis) := by
  simp [D]

theorem cube9 {x y : ℤ} (e : x ≡ y [ZMOD 3]) : x^3 ≡ y^3 [ZMOD 9] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp e
  exact Int.modEq_iff_dvd.mpr ⟨k*x^2+3*k^2*x+3*k^3,by rw [show y=x+3*k by omega];ring⟩

theorem ram_f (hu : u ≡ 1 [ZMOD 3]) :
    f (ramified u * ((-u:ℤ):Eis) * ((-u:ℤ):Eis)) ≡ 2 [ZMOD 9] := by
  have hu' : Rel 3 (ramified u) ⟨1,1⟩ :=
    ⟨by change -1-u ≡ 1 [ZMOD 3];unfold Int.ModEq at *;omega,by change (-2:ℤ) ≡ 1 [ZMOD 3];decide⟩
  have h := (hu'.mul (Rel.cast hu.neg)).mul (Rel.cast hu.neg)
  exact ((cube9 h.1).add (cube9 h.2)).trans (by decide +kernel)

theorem delta (r : Range b P M) : ∃ T : Eis, Made b T ∧
    (b%9=3 → f T ≡ 2 [ZMOD 9]) ∧ (b%9≠3 → f T=1) ∧
    ∀ p : ℕ, p.Prime → p≤P → p≠3 → Rel p T 1 := by
  by_cases h : b%9=3
  · let u := b/3
    have hu : u ≡ 1 [ZMOD 3] := by unfold u Int.ModEq;omega
    have he : b=3*u := by unfold u;omega
    obtain ⟨V,hv,ev,sv⟩ := third_factor r (A:=⟨1,2⟩) (B:=1) (U:=ramified u)
      (by rw [he];exact ram_eq u) 3
    obtain ⟨W,hw,ew,sw⟩ := third_factor r (A:=0) (B:=1) (U:=((-u:ℤ):Eis))
      (by rw [he];exact vanishing_eq u) 1
    refine ⟨V*W*W,(hv.mul hw).mul hw,fun _ => ?_,fun ne => (ne h).elim,?_⟩
    · exact (((ev.mul ew).mul ew).f.of_dvd (by decide : (9:ℤ)∣27)).trans (ram_f hu)
    intro p hp hl ne
    have cp : IsCoprime (p:ℤ) 3 := by
      apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
      exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ne
    apply Rel.cancel (cp.pow_right (n:=3))
    convert (((sv p hp hl ne).mul (sw p hp hl ne)).mul (sw p hp hl ne)) using 1 <;>
      push_cast <;> ring
  exact ⟨1,.one _,fun he => (h he).elim,fun _ => by decide +kernel,fun _ _ _ _ => .refl _⟩

#print axioms delta

end ThreeCubesResearch.ResidualTransfer
