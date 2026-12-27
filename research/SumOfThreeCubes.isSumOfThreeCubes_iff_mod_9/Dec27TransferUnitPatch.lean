import Dec27TransferUnitLift

/-! Patching unit prescriptions on any finite set of eligible primes. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M N m s : ℕ} {b : ℤ} {U V : Eis}

theorem combine_at {c d : ℤ} (hs : 0<M)
    (h : ∀ p : ℕ, p.Prime → p∣M → c ≡ d [ZMOD (p:ℤ)^M]) :
    c ≡ d [ZMOD M] := by
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases hk : k=0
  · simp [hk]
  have dp : p∣M := (dvd_pow_self p hk).trans hpk

  have lt : k≤M := (Nat.lt_two_pow_self (n:=k)).le.trans
    ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_of_dvd hs hpk))
  have hh := Int.modEq_iff_dvd.mp ((h p hp dp).of_dvd (pow_dvd_pow (p:ℤ) lt))
  simpa using Int.natAbs_dvd_natAbs.mpr hh

theorem rel_combine (hs : 0<s) (ds : s∣N)
    (h : ∀ p : ℕ, p.Prime → p∣s → Rel ((p:ℤ)^(N+1)) U V) (hn : 0<N) :
    Rel s U V := by
  have le : s≤N+1 := (Nat.le_of_dvd hn ds).trans (Nat.le_succ N)
  have w (p : ℕ) (hp : p.Prime) (dp : p∣s) :=
    (h p hp dp).of_dvd (pow_dvd_pow (p:ℤ) le)
  exact ⟨combine_at hs (fun p hp dp => (w p hp dp).1),combine_at hs (fun p hp dp => (w p hp dp).2)⟩

theorem mix_at (Q k : ℕ) (A : ℕ → Eis) :
    ∃ C : Eis, ∀ p : ℕ, p.Prime → p≤Q → Rel ((p:ℤ)^k) C (A p) := by
  obtain ⟨x,hx⟩ := mix_int Q (fun p => (A p).re) (fun _ => k)
  obtain ⟨y,hy⟩ := mix_int Q (fun p => (A p).im) (fun _ => k)
  exact ⟨⟨x,y⟩,fun p hp hl => ⟨hx p hp hl,hy p hp hl⟩⟩

theorem unit_patch (g : Good b P m) (cu : IsCoprime (m:ℤ) U.norm) (Q N : ℕ) :
    ∃ V : Eis, Made b V ∧ Free Q V.norm ∧
      ∀ p : ℕ, p.Prime → p≤Q → Rel ((p:ℤ)^(N+1)) V (if p∣m then U else 1) := by
  have sol (p : ℕ) (hp : p.Prime) :
      ∃ A B C E T : Eis, Rel ((p:ℤ)^(N+1)) (D b A B*D b C E*T^3) (if p∣m then U else 1) := by
    split
    next dp =>
      have dv : (p:ℤ)∣(m:ℤ) := by exact_mod_cast dp
      obtain ⟨_,sp,nb,_⟩ := g.prime p hp dv
      exact split_unit hp sp nb (cu.of_isCoprime_of_dvd_left dv) N
    next => exact ⟨1,0,1,0,1,by simp [D];exact Rel.refl _⟩
  choose! A B C E T sol' using sol
  obtain ⟨a,ha⟩ := mix_at Q (N+1) A
  obtain ⟨b',hb⟩ := mix_at Q (N+1) B
  obtain ⟨c,hc⟩ := mix_at Q (N+1) C
  obtain ⟨e,he⟩ := mix_at Q (N+1) E
  obtain ⟨t,ht⟩ := mix_at Q (N+1) T
  let V := D b a b'*D b c e*t^3
  have made : Made b (t^3) := by simpa [D] using Made.diff b t 0
  have v (p : ℕ) (hp : p.Prime) (hl : p≤Q) :
      Rel ((p:ℤ)^(N+1)) V (if p∣m then U else 1) :=
    ((((ha p hp hl).D (hb p hp hl) b).mul ((hc p hp hl).D (he p hp hl) b)).mul
      ((ht p hp hl).pow 3)).trans (sol' p hp)
  refine ⟨V,((Made.diff ..).mul (Made.diff ..)).mul made,?_,v⟩
  intro p hp hl hd
  have dp := ((v p hp hl).norm.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero N))).dvd_iff.mp hd
  split at dp
  next h =>
    have cp := cu.of_isCoprime_of_dvd_left (show (p:ℤ)∣(m:ℤ) by exact_mod_cast h)
    exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp cp dp
  next => exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (by simpa using dp)

#print axioms unit_patch

end ThreeCubesResearch.ResidualTransfer
