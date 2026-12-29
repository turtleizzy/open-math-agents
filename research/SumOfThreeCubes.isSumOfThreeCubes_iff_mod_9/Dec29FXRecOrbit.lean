import Dec29FXRecReduce

/-! Return of a residue pair with nonzero entries at arbitrarily
large depths. -/

namespace ThreeCubesResearch.FX.Rec

def Units (P : Point F3) : Prop := P.x ≠ 0 ∧ P.y ≠ 0

structure Reference (n : ℤ) (P : Point ℤ) : Prop where
  on : (param n 0).On P
  units : Units P.red
  div : P.red.l=0

variable {n : ℤ} {P Q : Point ℤ}

theorem active (hn : (n:F3) ≠ 0) (k : ℕ) : Active (param n k).red := by
  induction k with
  | zero => exact ⟨by simp [Coef.red,param],hn⟩
  | succ k ih => rw [param,Coef.red_next];exact ih.next

theorem zero_branch (hn : (n:F3)=0) (r : Reference n P) (k : ℕ) :
    (param n k).red.c=0 ∧ Units (orbit n P k).red := by
  induction k with
  | zero => exact ⟨hn,r.units⟩
  | succ k ih =>
    rw [param,Coef.red_next,orbit,Coef.red_step]
    have e := Coef.exchange (Coef.red_on (orbit_on r.on k))
    refine ⟨by simp [Coef.next,ih.1], ih.2.2,fun l => ?_⟩
    rw [l,mul_zero,ih.1,sub_zero] at e
    exact pow_ne_zero 3 ih.2.2 e.symm

theorem reference_inj (r : Reference n P) (h : (param n 0).On Q) (k : ℕ)
    (e : (orbit n P k).red=(orbit n Q k).red) : P.red=Q.red := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [orbit,orbit,Coef.red_step,Coef.red_step] at e
    apply ih
    apply same_input (Coef.red_on (orbit_on r.on k)) (Coef.red_on (orbit_on h k)) e
    by_cases hn : (n:F3)=0
    · exact .inr (zero_branch hn r k)
    · exact .inl (active hn k)

def key (n : ℤ) (P : Point ℤ) (k : ℕ) : Coef F3 × Point F3 :=
  ((param n k).red,(orbit n P k).red)

theorem key_back (hn : (n:F3) ≠ 0) (r : Reference n P) {i j : ℕ}
    (e : key n P (i+1)=key n P (j+1)) : key n P i=key n P j := by
  unfold key at *
  rw [param,param,orbit,orbit,Coef.red_next,Coef.red_next,Coef.red_step,Coef.red_step] at e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have g := (active hn i).back a
  have z := Coef.red_on (orbit_on r.on j)
  rw [←g] at b z
  exact Prod.ext g (same_input (Coef.red_on (orbit_on r.on i)) z b (.inl (active hn i)))

theorem key_sub (hn : (n:F3) ≠ 0) (r : Reference n P) {i d : ℕ}
    (e : key n P i=key n P (i+d)) : key n P 0=key n P d := by
  induction i with
  | zero => simpa using e
  | succ i ih =>
    rw [Nat.succ_add] at e
    exact ih (key_back hn r e)

theorem repeat_units (r : Reference n P) (N : ℕ) :
    ∃ k > N, Units (orbit n P k).red := by
  by_cases hn : (n:F3)=0
  · exact ⟨N+1,by omega,(zero_branch hn r _).2⟩
  obtain ⟨a,b,l,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun x : ℕ => key n P (x*(N+1)))
  have aux (i j : ℕ) (le : i<j)
      (e : key n P (i*(N+1))=key n P (j*(N+1))) :
      ∃ k > N, Units (orbit n P k).red := by
    let d := (j-i)*(N+1)
    have u : i*(N+1)+d=j*(N+1) := by
      unfold d
      rw [←add_mul,Nat.add_sub_of_le le.le]
    rw [←u] at e
    have g := congrArg Prod.snd (key_sub hn r e)
    refine ⟨d,(Nat.lt_succ_self N).trans_le (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
    change P.red=(orbit n P d).red at g
    rw [←g]
    exact r.units
  rcases lt_or_gt_of_ne l with u|u
  · exact aux a b u h
  · exact aux b a u h.symm

#print axioms zero_branch
#print axioms reference_inj
#print axioms key_back
#print axioms repeat_units

end ThreeCubesResearch.FX.Rec
