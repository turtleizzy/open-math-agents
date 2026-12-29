import Dec29ICNLevel

/-! The forward residue itinerary selects a fixed terminal mark on an
arithmetic progression, without requiring a unit coefficient at three. -/
namespace ThreeCubesResearch.ICN
variable {k : ℕ} {p : ℤ}

def red (k : ℕ) : Mark k →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (by omega : k+1≠0)) _

theorem mark_unit {a : Mark k} (h : red k a ≠ 0) : IsUnit a := by
  let u := a.val
  have hu : (u:Mark k)=a := ZMod.natCast_zmod_val _
  have t : ¬ 3∣u := by
    intro e
    apply h
    rw [←hu,map_natCast]
    exact (ZMod.natCast_eq_zero_iff u 3).mpr e
  rw [←hu]
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr t).symm.pow_right _)

def strand (p : ℤ) (t s : Mark k) : ℕ → Mark k × Mark k
  | 0 => (t,s)
  | i+1 =>
    let v := strand p t s i
    (v.2,v.1⁻¹*(v.2^3+lev p (i+1)))

def pair3 (p : ℤ) (t s : Mark k) (i : ℕ) : ZMod 3 × ZMod 3 :=
  (red k (strand p t s i).1,red k (strand p t s i).2)

def hop (v : ZMod 3 × ZMod 3) := (v.2,v.1*v.2)

variable {t s : Mark k}

theorem strand_step (h : (pair3 p t s i).1≠0) :
    (strand p t s (i+1)).1=(strand p t s i).2 ∧
    (strand p t s i).1*(strand p t s (i+1)).2 =
      (strand p t s i).2^3+lev p (i+1) := by
  rw [strand]
  exact ⟨rfl,by dsimp only;rw [←mul_assoc,ZMod.mul_inv_of_unit _ (mark_unit h),one_mul]⟩

theorem pair3_step (p3 : (3:ℤ)∣p) (h : (pair3 p t s i).1≠0) :
    pair3 p t s (i+1) = hop (pair3 p t s i) := by
  obtain ⟨e,j⟩ := strand_step h
  have r := congrArg (red k) j
  rw [map_mul,map_add,map_pow,map_intCast,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
      (lev_three p3 (i+1)),add_zero,show ∀ a:ZMod 3,a^3=a by decide] at r
  unfold pair3 at h ⊢
  unfold hop
  refine Prod.ext ?_ ?_
  · exact congrArg (red k) e
  dsimp only
  rw [←r,←mul_assoc,←pow_two,(show ∀ a:ZMod 3,a≠0→a^2=1 by decide) _ h,one_mul]

structure Admissible (p : ℤ) (t s : Mark k) : Prop where
  three : (3:ℤ)∣p
  left : red k t≠0
  opp : red k s= -red k t

theorem Admissible.units (v : Admissible p t s) (i : ℕ) :
    (pair3 p t s i).1≠0 ∧ (pair3 p t s i).2≠0 := by
  induction i with
  | zero => exact ⟨v.left,show red k s≠0 by rw [v.opp];exact neg_ne_zero.mpr v.left⟩
  | succ i h =>
    rw [pair3_step v.three h.1]
    exact ⟨h.2,mul_ne_zero h.1 h.2⟩

theorem Admissible.cycle (v : Admissible p t s) (i : ℕ) :
    pair3 p t s (3*i)=pair3 p t s 0 := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [Nat.mul_succ,pair3_step v.three (v.units (3*i+2)).1,
      pair3_step v.three (v.units (3*i+1)).1,pair3_step v.three (v.units (3*i)).1,h]
    exact (show ∀ u, u.1≠0 → u.2≠0 → hop (hop (hop u))=u by decide)
      _ (v.units 0).1 (v.units 0).2

theorem Admissible.end (v : Admissible p t s) (i : ℕ) :
    red k (strand p t s (3*i+1)).2= -1 := by
  change (pair3 p t s (3*i+1)).2= -1
  rw [pair3_step v.three (v.units (3*i)).1,v.cycle]
  change red k t*red k s= -1
  rw [v.opp,mul_neg,←pow_two,(show ∀ a:ZMod 3,a≠0→a^2=1 by decide) _ v.left]

def pack (p : ℤ) (t s : Mark k) (i : ℕ) :=
  (strand p t s i,(lev p i:Mark k),(rate p i:Mark k))

def advance (v : (Mark k × Mark k) × Mark k × Mark k) :=
  ((v.1.2,v.1.1⁻¹*(v.1.2^3+v.2.1*v.2.2)),v.2.1*v.2.2,v.2.1*v.2.2*v.2.2)

theorem pack_succ (p : ℤ) (t s : Mark k) (i : ℕ) :
    pack p t s (i+1) = advance (pack p t s i) := by
  unfold pack advance
  rw [strand,(lev_move p i).2,(lev_move p i).1]
  push_cast
  rfl

theorem pack_add {i j : ℕ} (h : pack p t s i = pack p t s j) (u : ℕ) :
    pack p t s (i+u) = pack p t s (j+u) := by
  induction u with
  | zero => exact h
  | succ u ih => rw [←add_assoc,←add_assoc,pack_succ,pack_succ,ih]

theorem pack_period (p : ℤ) (t s : Mark k) : ∃ D : ℕ, 0 < D ∧ 3∣D ∧ ∃ B : ℕ,
    ∀ j, D∣j → B≤j → strand p t s (j+1)=strand p t s (B+1) ∧ 3∣B := by
  obtain ⟨u,v,h,g⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => pack p t s (3*i+1))
  obtain ⟨i,j,q,e⟩ : ∃ i j : ℕ, i<j ∧ pack p t s (3*i+1)=pack p t s (3*j+1) := by
    rcases lt_or_gt_of_ne h with f|f
    · exact ⟨u,v,f,g⟩
    exact ⟨v,u,f,g.symm⟩
  let D := 3*(j-i)
  let B := D*(i+1)
  have d : 0 < D := by dsimp [D];omega
  have b : 3*i≤B := by
    have m : 3≤D := by dsimp [D];omega
    dsimp [B]
    nlinarith
  have de : 3∣D := dvd_mul_right _ _
  refine ⟨D,d,de,B,?_⟩
  intro j' dj bj
  refine ⟨?_,dvd_mul_of_dvd_left de _⟩
  obtain ⟨r,hr⟩ := Nat.dvd_sub dj (show D∣B from dvd_mul_right _ _)
  have w (z : ℕ) : pack p t s (B+1)=pack p t s (B+D*z+1) := by
    induction z with
    | zero => simp
    | succ z ih =>
      rw [Nat.mul_succ]
      refine ih.trans ?_
      have f := pack_add e (B-3*i+D*z)
      rw [show 3*i+1+(B-3*i+D*z)=B+D*z+1 by omega,
        show 3*j+1+(B-3*i+D*z)=B+(D*z+D)+1 by dsimp [D];omega] at f
      exact f
  have ir := w r
  rw [show B+D*r=j' by omega] at ir
  exact (congrArg Prod.fst ir).symm

#print axioms Admissible.end
#print axioms pack_period
end ThreeCubesResearch.ICN
