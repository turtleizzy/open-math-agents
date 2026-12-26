import Dec26TriStep

/-! Real local solutions at every 3-power. A single choice of the
linear coefficient can be kept through all powers. -/
namespace ThreeCubesResearch.TriLift
open NormGrid

def Base (n L P : ℤ) : Prop := (L:ZMod 3)=1 ∧
  (((n%9=0 ∨ n%9=2) ∧ 9∣L-P) ∨ ((n%9=6 ∨ n%9=8) ∧ 9∣4*L-P))

private theorem begin_three {n L P : ℤ} (h : Base n L P) :
    ∃ v : ℤ, Class n L 1 v 1 ∧ 3 ∣ lin n 1 v 1-1 ∧ 3 ∣ quad 1 v 1 ∧
      9 ∣ L*cub n 1 v 1-P := by
  have zz (e : ℤ) (he : n%9=e) : n ≡ e [ZMOD 9] :=
    show n%9=e%9 from by omega
  have eq (a : ℤ) (ha : n%3=a) : (n:ZMod 3)=(a:ZMod 3) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show n%3=a%3 by omega)
  have first (v a r : ℤ) (ha : n%9=a) (hc : cub a 1 v 1 ≡ r [ZMOD 9])
      (he : 9 ∣ r*L-P) : 9 ∣ L*cub n 1 v 1-P := by
    have z := zz a ha
    have e : cub n 1 v 1 ≡ cub a 1 v 1 [ZMOD 9] := by
      simp only [cub,N,mul_one,one_pow]
      exact (((z.mul_right (v^3)).add_left 1).add (z.pow 2)).sub ((z.mul_left 3).mul_right v)
    apply Int.modEq_iff_dvd.mp
    exact (Int.modEq_iff_dvd.mpr he : P ≡ r*L [ZMOD 9]).trans
      (by rw [_root_.mul_comm r]; exact (e.trans hc).symm.mul_left L)
  obtain ⟨hL,⟨h|h,hh⟩|⟨h|h,hh⟩⟩ := h
  · refine ⟨-1,⟨hL,by decide,by decide,Or.inl ⟨?_,by decide⟩⟩,?_,by decide,
      first _ _ 1 h (by decide) (by simpa using hh)⟩
    · simpa using eq 0 (by omega)
    · unfold lin; omega
  · refine ⟨1,⟨hL,by decide,by decide,Or.inr ⟨?_,by decide⟩⟩,?_,by decide,
      first _ _ 1 h (by decide) (by simpa using hh)⟩
    · simpa using eq 2 (by omega)
    · unfold lin; omega
  · refine ⟨-1,⟨hL,by decide,by decide,Or.inl ⟨?_,by decide⟩⟩,?_,by decide,
      first _ _ 4 h (by decide) hh⟩
    · simpa using eq 0 (by omega)
    · unfold lin; omega
  · refine ⟨1,⟨hL,by decide,by decide,Or.inr ⟨?_,by decide⟩⟩,?_,by decide,
      first _ _ 4 h (by decide) hh⟩
    · simpa using eq 2 (by omega)
    · unfold lin; omega

theorem real_three {n L P : ℤ} (h : Base n L P) (k : ℕ) :
    ∃ x y z : ℤ, 3^k ∣ lin n x y z-1 ∧ 3^k ∣ quad x y z ∧ 3^k ∣ L*cub n x y z-P := by
  have strong (i : ℕ) : ∃ x y z : ℤ, Class n L x y z ∧ 3^(i+1) ∣ lin n x y z-1 ∧
      3^(i+1) ∣ quad x y z ∧ 3*3^(i+1) ∣ L*cub n x y z-P := by
    induction i with
    | zero =>
      obtain ⟨v,hc,h1,h2,h3⟩ := begin_three h
      exact ⟨1,v,1,hc,h1,h2,h3⟩
    | succ i ih =>
      obtain ⟨x,y,z,hc,h1,h2,h3⟩ := ih
      rw [pow_succ' (3:ℤ) (i+1)]
      exact step (dvd_pow_self _ (Nat.succ_ne_zero _)) hc h1 h2 h3
  obtain ⟨x,y,z,_,h1,h2,h3⟩ := strong k
  have hd : (3:ℤ)^k ∣ 3^(k+1) := pow_dvd_pow _ (Nat.le_succ k)
  exact ⟨x,y,z,hd.trans h1,hd.trans h2,hd.trans ((dvd_mul_left _ _).trans h3)⟩

#print axioms real_three
end ThreeCubesResearch.TriLift
