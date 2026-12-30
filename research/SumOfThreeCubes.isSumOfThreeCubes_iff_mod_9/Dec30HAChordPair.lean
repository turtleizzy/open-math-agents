import Dec30HAChordRow

/-! Each row has full compatibility. They also agree with one another at all prime powers away from one finite squarefree modulus. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice
variable {X Y Z : Vec} {U : ℕ → Vec}

open SumOfThreeCubes PrimeDenominatorForms

structure ChordPair (n E C : ℤ) (T U : ℕ → Vec) : Prop where
  first : Row n T
  second : Row n U
  pos : 0 < C
  data : ∀ q g B : ℕ, Cut E q g B →
    Same g (T q) (U q) ∧ sz (T q) ≤ C*q*B.sqrt ∧ sz (U q) ≤ C*q*g

theorem twin_of_rows {H : ℤ} (h : Family n E Y C T) (u : Secondary n D E X Y H U) :
    ChordPair n E (max C H) T U := by
  refine ⟨⟨h.compatible,h.accurate⟩,u.row,h.pos.trans_le (le_max_left ..),?_⟩
  intro q g B k
  have p : 0 < q := k.eq ▸ Nat.mul_pos k.gp k.bp
  obtain ⟨a,b,t,d,_,_,c,_⟩ := h.data q p
  obtain ⟨rfl,rfl⟩ := cut_unique d k
  obtain ⟨v,_,_,l⟩ := u.data q _ _ d
  have m := family_estimate h p
  rw [part_eq d] at m
  refine ⟨?_,m.trans ?_,l.trans ?_⟩
  · intro i
    apply Int.modEq_iff_dvd.mpr
    exact QuadLift.cancel d.dg.symm ((c.good i).trans
      ((v i).of_dvd (dvd_pow_self _ (by decide : 2≠0))).symm)
  · gcongr
    exact le_max_left ..
  gcongr
  exact le_max_right ..

theorem ChordValue.twins (h : ChordValue n d) : ∃ C T U, ChordPair n d C T U := by
  obtain ⟨D,X,Y,p,f⟩ := h
  obtain ⟨C,T,t⟩ := f.all
  have nz : (d:ℤ) ≠ 0 := Int.natAbs_pos.mp (Nat.zero_lt_one.trans f.big)
  obtain ⟨H,U,u⟩ := secondary p nz
  exact ⟨max C H,T,U,twin_of_rows t u⟩

theorem twin_const (h : IsSumOfThreeCubes n) (D : ℤ) : ∃ C T U, ChordPair n D C T U := by
  obtain ⟨x,y,z,e⟩ := h
  let V : Vec := ![x,y,z]
  have v : Row n (fun _ => V) := ⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [cube,V,e]⟩
  have hC : 0 < sz V+1 := by linarith [sz_nonneg V]
  refine ⟨sz V+1,fun _ => V,fun _ => V,v,v,hC,?_⟩
  intro q g B k
  have l (a : ℕ) (s : 0 < a) : sz V ≤ (sz V+1)*q*a := by
    have p : 0 < q := k.eq ▸ Nat.mul_pos k.gp k.bp
    rw [mul_assoc]
    have w : 1 ≤ (q:ℤ)*a := by exact_mod_cast (show 1 ≤ q*a from Nat.mul_pos p s)
    exact (show sz V ≤ sz V+1 by omega).trans (le_mul_of_one_le_right hC.le w)
  exact ⟨fun _ => Int.ModEq.refl _,l _ (Nat.sqrt_pos.mpr k.bp),l _ k.gp⟩

theorem twins (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (L : ℕ) :
    ∃ d : ℕ, LargeFactors L d ∧ Squarefree d ∧ ∃ C T U, ChordPair n d C T U := by
  by_cases h : IsSumOfThreeCubes n
  · obtain ⟨p,hp,t⟩ := Nat.exists_infinite_primes (L+1)
    have l : LargeFactors L p :=
      ⟨hp,fun q hq dv => (Nat.prime_dvd_prime_iff_eq hq t).mp dv ▸ (show L < p from hp)⟩
    exact ⟨p,l,t.squarefree,twin_const h _⟩
  obtain ⟨d,k,s,c⟩ := squarefree_chord ok h L
  exact ⟨d,k,s,c.twins⟩

theorem twins_prime (pv : BinaryCubicPrimeValues) (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (L : ℕ) : ∃ p : ℕ, L < p ∧ p.Prime ∧ ∃ C T U, ChordPair n p C T U := by
  by_cases h : IsSumOfThreeCubes n
  · obtain ⟨p,hp,t⟩ := Nat.exists_infinite_primes (L+1)
    exact ⟨p,hp,t,twin_const h _⟩
  obtain ⟨p,l,hp,c⟩ := prime_chord pv ok h L
  exact ⟨p,l,hp,c.twins⟩

#print axioms twins
#print axioms twins_prime

end
end ThreeCubesResearch.HA
