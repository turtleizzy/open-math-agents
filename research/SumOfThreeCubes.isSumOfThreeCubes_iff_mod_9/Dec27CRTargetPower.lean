import Dec27CRTargetSextic

/-! Simultaneous congruences on a cubic residual and a sextic multiplier. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

structure SexticPlan (b : ℤ) (d e : ℕ) : Prop where
  pos : 0<e
  good : Eligible b e
  avoid : e.Coprime (42*b.natAbs*d)
  four : ∀ p : ℕ, p.Prime → p∣e → p%4=1

variable {b R W y : ℤ} {d e : ℕ}

theorem SexticPlan.prescription (g : SexticPlan b d e)
    (hw : ∀ p : ℕ, p.Prime → p∣e → (p:ℤ)∣W) :
    ∃ y : ℤ, Prescription b d e y ∧ sextic b y ≡ W [ZMOD e] := by
  have loc (p : ℕ) (pp : p.Prime) (pe : p∣e) :
      ∃ k : ℤ, sextic b k ≡ W [ZMOD (p:ℤ)^(e.factorization p)] := by
    obtain ⟨hs,hn,hr⟩ := g.good p pp pe
    exact sextic_lift pp hs (g.four p pp pe) hn hr (hw p pp pe) _
  let Q (p : ℕ) (r : ℤ) := p∣e → sextic b r ≡ W [ZMOD (p:ℤ)^(e.factorization p)]
  have hh (p : ℕ) (pp : p.Prime) (_ : p≤e) :
      ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r := by
    by_cases pe : p∣e
    · obtain ⟨a,ha⟩ := loc p pp pe
      exact ⟨a,e.factorization p,fun _ h _ => (sextic_move h b).trans ha⟩
    exact ⟨0,0,fun _ _ d => (pe d).elim⟩
  obtain ⟨x,P,_,_,ha⟩ := patch e Q hh
  let y := x+P*0
  have hy : sextic b y ≡ W [ZMOD e] := by
    apply Int.modEq_iff_dvd.mpr
    exact assemble_d g.pos (fun p pp pe => (ha 0 p pp (Nat.le_of_dvd g.pos pe) pe).dvd)

  have reg (p : ℕ) (pp : p.Prime) (dv : (p:ℤ)∣e) :
      ¬(p:ℤ)∣y^3+8*b ∧ ¬(p:ℤ)∣y^3-b := by
    have pe : p∣e := by exact_mod_cast dv
    obtain ⟨hs,hn,_⟩ := g.good p pp pe
    exact (sextic_regular_mod pp hs hn ((hy.of_dvd dv).dvd_iff.mpr (hw p pp pe))).2
  refine ⟨y,⟨g.pos,?_,g.avoid,?_,?_⟩,hy⟩
  · exact fun p pp pe => (g.good p pp (by exact_mod_cast pe)).1
  · exact coprime_of_prime (fun p pp dv => (reg p pp dv).1)
  exact coprime_of_prime (fun p pp dv => (reg p pp dv).2)

theorem sextic_progression (f : Plan b d) (g : SexticPlan b d e)
    (hr : ∀ p : ℕ, p.Prime → p∣d → (p:ℤ)∣R)
    (hw : ∀ p : ℕ, p.Prime → p∣e → (p:ℤ)∣W) (M : ℕ) :
    ∃ y : ℤ, Prescription b d e y ∧ ∃ A B C : ℤ, 0<A ∧ ∀ i : ℤ,
      TargetRow b d e y R M (A*i^2+B*i+C) ∧
      sextic b (A*i^2+B*i+C) ≡ W [ZMOD e] := by
  obtain ⟨y,q,h⟩ := g.prescription hw
  obtain ⟨A,B,C,pa,s⟩ := target_progression f q hr M
  exact ⟨y,q,A,B,C,pa,fun i => ⟨s i,(sextic_move (s i).base b).trans h⟩⟩

theorem SexticPlan.square (g : SexticPlan b d e) : SexticPlan b d (e*e) := by
  refine ⟨Nat.mul_pos g.pos g.pos,?_,?_,?_⟩
  · exact fun p pp pe => g.good p pp ((pp.dvd_mul.mp pe).elim id id)
  · by_contra bad
    obtain ⟨p,pp,pe,h⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,(pp.dvd_mul.mp pe).elim id id,h⟩) g.avoid
  exact fun p pp pe => g.four p pp ((pp.dvd_mul.mp pe).elim id id)

theorem exact_sextic_progression (f : Plan b d) (g : SexticPlan b d e)
    (hr : ∀ p : ℕ, p.Prime → p∣d → (p:ℤ)∣R) (u : ℤ) (M : ℕ) :
    ∃ y : ℤ, Prescription b d (e*e) y ∧ ∃ A B C : ℤ, 0<A ∧ ∀ i : ℤ,
      TargetRow b d (e*e) y R M (A*i^2+B*i+C) ∧
      ∃ w : ℤ, sextic b (A*i^2+B*i+C)=e*w ∧ w ≡ u [ZMOD e] := by
  have hw (p : ℕ) (pp : p.Prime) (pe : p∣e*e) : (p:ℤ)∣e*u := by
    have v : p∣e := (pp.dvd_mul.mp pe).elim id id
    exact dvd_mul_of_dvd_left (by exact_mod_cast v) _
  obtain ⟨y,q,A,B,C,pa,s⟩ := sextic_progression f g.square hr hw M
  refine ⟨y,q,A,B,C,pa,?_⟩
  intro i
  obtain ⟨h,t⟩ := s i
  rw [Nat.cast_mul] at t
  obtain ⟨v,e'⟩ := t.symm.dvd
  exact ⟨h,u+e*v,by linear_combination e',Int.ModEq.symm
    (Int.modEq_iff_dvd.mpr ⟨v,by ring⟩)⟩

#print axioms SexticPlan.prescription
#print axioms sextic_progression
#print axioms exact_sextic_progression
end ThreeCubesResearch.CRSplit.Full
