import Dec30LadderMain
import Dec29RootBarrierTarget

/-! An exact signed reduction using the balanced two-fifths threshold. -/
namespace ThreeCubesResearch.Ladder

open Stride FX.Mesh XS DyadicCount SumOfThreeCubes RootBarrier

def Regular (D : ℤ) (A : Vec) (T : ℕ → Vec) (b : ℕ) :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣D → ∃ i : Fin 3,
    (¬(p:ℤ)∣A i) ∧ Balanced (RootBarrier.turn i A) (fun q => RootBarrier.turn i (T q)) p b

def BalancedRate (n : ℤ) (a b : ℕ) :=
  ∃ (T : ℕ → Vec) (D : ℤ) (A : Vec) (E : ℕ), Row n T ∧ 0< D ∧ 0< E ∧
    (∀ r : ℕ, Seven.anchored D A T (1+E*r)) ∧ Regular D A T b ∧ Slow a b T

variable {n D : ℤ} {A : Vec} {E a b : ℕ} {T : ℕ → Vec}

theorem integral (f : Fixed n D A E T) (nd : 0< D) (hn : ∀ y : ℤ, y^3≠n)
    (w : Regular D A T b) (s : Slow a b T) (rate : 5*a<2*b) : D=1 := by
  by_contra bad
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show D.natAbs≠1 by omega)
  have hd := Int.natCast_dvd.mpr dv
  obtain ⟨i,h,wide⟩ := w p hp hd
  have t := f.turn i p hp.pos
  have u : Bad D (RootBarrier.turn i A) (E*p) p :=
    ⟨hp,dvd_mul_left _ _,hd,by simpa [RootBarrier.turn] using h,no_zero t hn nd.ne'⟩
  apply threshold t u _ rate wide
  obtain ⟨C,N,k⟩ := s
  exact ⟨C,N,fun q e => (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (k q e)⟩

theorem balanced_iff (n : ℤ) (r : 5*a<2*b) :
    BalancedRate n a b ↔ IsSumOfThreeCubes n := by
  constructor
  · rintro ⟨T,D,A,E,row,d,e,g,w,s⟩
    by_cases z : ∃ y : ℤ, y^3=n
    · obtain ⟨y,h⟩ := z
      exact ⟨y,0,0,by simpa using h.symm⟩
    push Not at z
    have f := of_progression row e g
    have u := f.level
    rw [integral f d z w s r,one_pow,mul_one] at u
    exact ⟨A 0,A 1,A 2,u.symm⟩
  · rintro ⟨x,y,z,g⟩
    let V : Vec := ![x,y,z]
    have e : cube V=n := g.symm
    refine ⟨fun _ => V,1,V,1,⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [e]⟩,
      by decide,by decide,fun _ i => by simp,?_,sz V^b,0,fun q v => ?_⟩
    · intro p hp hd
      have t : p∣1 := by simpa using Int.natCast_dvd.mp hd
      exact (hp.not_dvd_one t).elim
    · exact le_mul_of_one_le_right (pow_nonneg (sz_nonneg V) _) (one_le_pow₀ (by omega))

theorem variable_iff :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    ∀ n : ℤ, AtRate n 1 2 → ∃ a b : ℕ, 5*a<2*b ∧ BalancedRate n a b := by
  constructor
  · intro h n g
    exact ⟨0,1,by decide,(balanced_iff n (by decide : 5*0<2*1)).mpr ((h n).mpr ((upper_iff n).mp g))⟩
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun g => ?_⟩
    obtain ⟨a,b,r,s⟩ := h n ((upper_iff n).mpr g)
    exact (balanced_iff n r).mp s

#print axioms integral
#print axioms balanced_iff
#print axioms variable_iff

end ThreeCubesResearch.Ladder
