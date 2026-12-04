import CubicResidueSixthTransfer

/-! Prime cancellation covers odd multiples of nine as well as multiples of 72. -/
namespace ThreeCubesResearch.ParitySixthTransfer
open SumOfThreeCubes RoughSixthPowerTransfer
open CubicResidueSixthTransfer (CubeResidue twist_residue)

def Normalized (h : ℤ) : Prop := ¬2∣h ∨ 8∣h

def Scale (n : ℤ) : ℤ :=
  (if 2∣n ∧ ¬8∣n then 2 else 1)*(if 9∣n then 1 else 3)

def Fixed : Prop := ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
    IsSumOfThreeCubes ((Scale n)^3*n) → IsSumOfThreeCubes n

def Transfer : Prop := ∃ B : ℕ, ∀ (p e : ℕ) (h : ℤ), p.Prime → B<p → Normalized h →
    ¬(p:ℤ)∣9*h → CubeResidue p h →
    IsSumOfThreeCubes ((p:ℤ)^(6*e)*(9*h)) → IsSumOfThreeCubes (9*h)

theorem normalize (n : ℤ) : ∃ h : ℤ, (Scale n)^3*n=9*h ∧ Normalized h := by
  let m := (Scale n)^3*n
  have facts : 9∣m ∧ (¬2∣m ∨ 8∣m) := by
    dsimp [m,Scale]
    split_ifs <;> norm_num <;> omega
  obtain ⟨⟨h,eq⟩,hm⟩ := facts
  exact ⟨h,eq,by unfold Normalized; omega⟩

theorem stable {h : ℤ} (q : ℕ) (hn : Normalized h) : Normalized ((q:ℤ)^6*h) := by
  by_cases he : (2:ℤ)∣(q:ℤ)
  · obtain ⟨v,hv⟩ := he
    exact Or.inr ⟨8*v^6*h,by rw [hv];ring⟩
  rcases hn with ho | h8
  · have pp : Prime (2:ℤ) := by norm_num
    exact Or.inl (fun hv => (pp.dvd_mul.mp hv).elim (fun hh => he (pp.dvd_of_dvd_pow hh)) ho)
  · exact Or.inr (dvd_mul_of_dvd_right h8 _)

theorem supply (h : ℤ) (hn : Normalized h) (M : ℕ) (hM : 0<M) :
    ∃ d : ℕ, 0<d ∧ M.Coprime d ∧ IsSumOfThreeCubes ((d:ℤ)^6*(9*h)) ∧
      ∀ p : ℕ, p.Prime → p∣d → CubeResidue p h := by
  rcases hn with ho | ⟨u,rfl⟩
  · simpa only [if_neg ho,CubeResidue] using CubicResidueSixthSupply.exists_at_parity h M hM
  · obtain ⟨d,hd,hc,hy,roots⟩ := CubicResidueSixthSupply.exists_avoiding u M hM
    refine ⟨d,hd,hc,by rwa [show 9*(8*u)=72*u by ring],?_⟩
    intro p hp hpd
    obtain ⟨x,v,eq⟩ := roots p hp hpd
    exact ⟨2*x,8*v,by linear_combination 8*eq⟩

theorem normalized_levels (ht : Transfer) (h : ℤ) (hn : Normalized h) :
    IsSumOfThreeCubes (9*h) := by
  by_cases hz : h=0
  · exact ⟨0,0,0,by simp [hz]⟩
  obtain ⟨B,cancel⟩ := ht
  have nz : 9*h≠0 := mul_ne_zero (by norm_num) hz
  obtain ⟨d,hd,hc,hy,roots⟩ := supply h hn
    (B.factorial*(9*h).natAbs) (Nat.mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.mpr nz))
  apply clear_power_twists 6 (9*h) d hd _ hy
  intro p e q hp hpd _ hpq
  obtain ⟨hb,hp0⟩ := prime_above_cutoff hc hp hpd
  have eq : (q:ℤ)^6*(9*h)=9*((q:ℤ)^6*h) := by ring
  have good := coprime_power 6 hp hpq hp0
  rw [eq] at good ⊢
  exact cancel p e _ hp hb (stable q hn) good (twist_residue q (roots p hp hpd))

theorem equivalence :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      Fixed ∧ Transfer := by
  constructor
  · intro h
    refine ⟨fun n hn _ => (h n).2 hn,⟨3,?_⟩⟩
    intro p e u hp hb hh hgood hroot hy
    apply (h _).2
    change ¬ ((9*u:ℤ)%9=4%9 ∨ (9*u:ℤ)%9=5%9)
    omega
  · rintro ⟨fixed,transfer⟩ n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun hn => fixed n hn ?_⟩
    obtain ⟨h,eq,nh⟩ := normalize n
    rw [eq]
    exact normalized_levels transfer h nh

#print axioms equivalence
end ThreeCubesResearch.ParitySixthTransfer
