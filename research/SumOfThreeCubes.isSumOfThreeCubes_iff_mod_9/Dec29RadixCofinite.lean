import Dec29RadixSpectrum
import UniformPrimeDenominatorTheorem

/-! Every finite set of tests holds simultaneously for all admissible signed levels. -/
namespace ThreeCubesResearch.Radix

variable {n : ℤ}

/-- One row for any prescribed finite set, with precise failure at the remaining denominator. -/
theorem avoidance (nz : n≠0) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (M : ℕ) (hm : M≠0) :
    ∃ (D : ℤ) (x y z : Digits 2), 1 < D.natAbs ∧ IsCoprime ((2*M:ℕ):ℤ) D ∧
      Strong x y z n ∧ ∀ p : ℕ, p.Prime →
        (Test p x y ↔ ¬(p:ℤ) ∣ D) ∧ (Test p x y → Mark n p x ∧ Mark n p y) := by
  obtain ⟨D,A,hD,cop,eq,cu⟩ :=
    UniformPrimeProgressions.finite_avoidance nz hn (2*M) (mul_ne_zero (by decide) hm)
  have c2 : IsCoprime D 2 := by
    have e : IsCoprime D (2*(M:ℤ)) := by simpa using cop.symm
    exact e.of_mul_right_left
  obtain ⟨x,y,z,hs,hx,hy,_⟩ :=
    lift (show 0 < 2 by decide) (by simpa using c2) eq (cu 0)
  refine ⟨D,x,y,z,hD,cop,hs,?_⟩
  intro p hp
  have tf := hx.test_iff hy hp (cu 0)
  refine ⟨tf,?_⟩
  intro t
  have cp := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr (tf.mp t)).symm
  have cd : IsCoprime D ((2*p:ℕ):ℤ) := by simpa using c2.mul_right cp
  have pos : 0 < 2*p := mul_pos (by decide) hp.pos
  obtain ⟨u,v,w,s,hu,hv,_⟩ := lift pos cd eq (cu 0)
  exact ⟨⟨2*p,pos,dvd_mul_right _ _,dvd_mul_left _ _,u,v,w,s.accurate,
    hx.meets hu c2 (dvd_mul_right _ _)⟩,⟨2*p,pos,dvd_mul_right _ _,dvd_mul_left _ _,v,w,u,
    s.accurate.rotate,hy.meets hv c2 (dvd_mul_right _ _)⟩⟩

theorem finite (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∃ x y z : Digits 2, Strong x y z n ∧
      ∀ p ∈ S, Test p x y ∧ Mark n p x ∧ Mark n p y := by
  by_cases nz : n=0
  · subst n
    refine ⟨constant 2 0,constant 2 0,constant 2 0,fun _ => by simp [constant],?_⟩
    intro p mem
    have hp := hs p mem
    have t : Track 1 0 (constant 2 0) := fun _ => by simp [constant]
    have m : Mark 0 p (constant 2 0) := ⟨2*p,mul_pos (by decide) hp.pos,dvd_mul_right _ _,
      dvd_mul_left _ _,constant _ 0,constant _ 0,constant _ 0,constant_accurate _ (by decide),
      fun r => ⟨r,r,le_rfl,le_rfl,by simp [constant]⟩⟩
    exact ⟨t.test t hp (Nat.prime_iff_prime_int.mp hp).not_dvd_one,m,m⟩
  let M : ℕ := ∏ p ∈ S, p
  have hm : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (hs p h).ne_zero)
  obtain ⟨D,x,y,z,_,c,strong,spec⟩ := avoidance nz hn M hm
  refine ⟨x,y,z,strong,?_⟩
  intro p mem
  have hp := hs p mem
  have hpm : p ∣ M := Finset.dvd_prod_of_mem (fun i : ℕ => i) mem
  have dd : (p:ℤ) ∣ ((2*M:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpm _)
  have t := (spec p hp).1.mpr (show ¬(p:ℤ) ∣ D by
    intro d
    obtain ⟨a,b,e⟩ := c
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
      (e ▸ dvd_add (dvd_mul_of_dvd_right dd a) (dvd_mul_of_dvd_right d b)))
  exact ⟨t,(spec p hp).2 t⟩

#print axioms avoidance
#print axioms finite

end ThreeCubesResearch.Radix
