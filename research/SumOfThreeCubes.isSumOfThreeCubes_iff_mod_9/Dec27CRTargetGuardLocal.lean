import Dec27CRTargetGuardField

/-! The complete set of local conditions on the quadratic parameter. -/
namespace ThreeCubesResearch.CRSplit.Full

variable {b h H K B C D t z y : ℤ} {p : ℕ}

theorem guard_frame (f : Plan b 1) :
    ∃ h H K B C D t z, Frame b 1 h H K B C D t z ∧ (¬(13:ℤ)∣b → (13:ℤ)∣z) := by
  by_cases n : (13:ℤ)∣b
  · obtain ⟨h,H,K,B,C,D,t,z,g,_⟩ := (Prescription.one b 1 0).frame f
    exact ⟨_,_,_,_,_,_,_,_,g,fun h => (h n).elim⟩
  have pp : Nat.Prime 13 := by decide
  have hn : ¬((13:ℕ):ℤ)∣b := n
  have u : IsCoprime ((13:ℕ):ℤ) b := cp_cast pp (cast_ne hn)
  have s : Split ((13:ℕ):ℤ) := by
    intro p hp d
    have eq : p=13 := (Nat.prime_dvd_prime_iff_eq hp pp).mp (by exact_mod_cast d)
    omega
  have q : Prescription b 1 13 0 := by
    refine ⟨by decide,s,?_,?_,?_⟩
    · have ha : Nat.Coprime 13 b.natAbs := by
        simpa [Int.isCoprime_iff_nat_coprime] using u
      simpa using Nat.Coprime.mul_right (by decide : Nat.Coprime 13 42) ha
    · have t : IsCoprime ((13:ℕ):ℤ) 8 := by
        simpa using s.two.pow_right (n:=3)
      simpa using t.mul_right u
    simpa using u.neg_right
  obtain ⟨h,H,K,B,C,D,t,z,g,hz⟩ := q.frame f
  exact ⟨_,_,_,_,_,_,_,_,g,fun _ => hz.dvd_iff.mpr (dvd_zero _)⟩

theorem BaseMark.safe (a : BaseMark b 1 p y 0) (pp : p.Prime) (hm : Mark b 1 p)
    (hy : y^3-b ≡ 1 [ZMOD 3]) : ¬(p:ℤ)∣sextic b y := by
  have nz : ¬(p:ℤ)∣y^3-b := fun d => pp.not_dvd_one (a.only pp hm hy d)
  have nd := cast_ne nz
  push_cast at nd
  intro div
  have h : sextic (b:ZMod p) (y:ZMod p)=0 := by
    simpa [sextic] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div
  rcases hm with eq|eq|⟨_,hb⟩|d
  · subst p
    have h₀ : ∀ n x : ZMod 3, x^3-n≠0 → sextic n x≠0 := by decide +kernel
    exact h₀ _ _ nd h
  · subst p
    have h₀ : ∀ n : ZMod 7, sextic n (base7 n)≠0 := by decide +kernel
    rw [a.seven rfl] at h
    exact h₀ _ h
  · let _ : Fact p.Prime := ⟨pp⟩
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hb
    have z : (y:ZMod p)≠0 := fun v => nd (by simp [v,e])
    exact pow_ne_zero 6 z (by simpa [sextic,e] using h)
  exact pp.not_dvd_one d

structure Guard (b : ℤ) (p : ℕ) (k : ℤ) : Prop where
  marked : Mark b 1 p → BaseMark b 1 p k 0
  cubic : ¬(p:ℤ)∣k^3-b
  mult : 2<p → ¬(p:ℤ)∣sextic b k

theorem Frame.guard_local (g : Frame b 1 h H K B C D t z)
    (hz : ¬(13:ℤ)∣b → (13:ℤ)∣z) (pp : p.Prime) :
    ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Guard b p (val D t z r) := by
  by_cases hm : Mark b 1 p
  · obtain ⟨a,k,ha⟩ := g.base_choose pp hm (R:=0) (fun _ => dvd_zero _)
    refine ⟨a,k,?_⟩
    intro r hr
    have f := ha r hr
    have he := (g.c.move r).mod_residual
    exact ⟨fun _ => f,fun d => pp.not_dvd_one (f.only pp hm he d),fun _ => f.safe pp hm he⟩
  by_cases p2 : p=2
  · obtain ⟨a,k,ha⟩ := g.c.local_open pp
    exact ⟨a,k,fun r hr => ⟨fun h => (hm h).elim,ha r hr,fun h => by omega⟩⟩
  have gt : 3<p := by have := pp.two_le;unfold Mark at hm;omega
  have nb : ¬(p:ℤ)∣b := fun t => hm (Or.inr (Or.inr (Or.inl ⟨gt,t⟩)))
  obtain ⟨a,ha,hs⟩ := g.c.safe pp gt (fun t => hm (Or.inr (Or.inl t))) nb
    (fun e => hz (by subst p;exact nb))
  let _ : Fact p.Prime := ⟨pp⟩
  refine ⟨a.val,1,?_⟩
  rw [pow_one]
  intro r hr
  have hv : (r:ZMod p)=a := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hr
  refine ⟨fun t => (hm t).elim,?_,fun _ => ?_⟩
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [val,hv] using ha
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [sextic,val,hv] using hs

#print axioms guard_frame
#print axioms Frame.guard_local
end ThreeCubesResearch.CRSplit.Full
