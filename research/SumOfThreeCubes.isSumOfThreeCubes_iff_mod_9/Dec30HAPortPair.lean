import Dec30HAPortMany
import Dec30HAChordSelector

/-! Every prime factor of the squarefree exceptional denominator supplies the common-pole lower bounds in the unresolved case. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


def both (T U : ℕ → Vec) (i : ℕ) := if i=0 then T else U

theorem pair_centered {H : ℤ} {S : ℕ → Vec} (u : Good n (d:ℤ) Y)
    (f : Family n d Y C T) (h : Secondary n D d X Y H S)
    (pr : p.Prime) (dv : p ∣ d) : Centered n d p 2 (both T S) := by
  have pole : (p:ℤ) ∣ d := by exact_mod_cast dv
  have nz : (d:ℤ) ≠ 0 := Int.natAbs_pos.mp (Nat.zero_lt_one.trans u.big)
  have a : ¬(p:ℤ) ∣ Y 0 := fun v =>
    (Nat.prime_iff_prime_int.mp pr).not_isUnit ((u.units 0).isUnit_of_dvd' pole v)
  intro i _
  have cut1 (g : ℕ) (gp : 0 < g) (co : d.Coprime g) : Cut d g g 1 :=
    ⟨mul_one _,gp,by decide,by simpa [Int.isCoprime_iff_nat_coprime] using co,0,by simp⟩
  by_cases z : i=0
  · rw [both,if_pos z]
    refine ⟨d,Y,0,⟨f.compatible,f.accurate⟩,nz,u.level,pole,a,?_⟩
    intro g gp co
    obtain ⟨g',B,t,e,_,_,c,_⟩ := f.data g gp
    obtain ⟨rfl,rfl⟩ := cut_unique (cut1 g gp co) e
    exact c.good
  rw [both,if_neg z]
  refine ⟨d,Y,0,h.row,nz,u.level,pole,a,?_⟩
  intro g gp co i
  exact ((h.data g g 1 (cut1 g gp co)).1 i).of_dvd (dvd_pow_self _ (by decide : 2≠0))

theorem sharp_pair (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hNI : ¬IsSumOfThreeCubes n) (L : ℕ) :
    ∃ (d : ℕ) (T S : ℕ → Vec) (C : ℤ),
      LargeFactors L d ∧ Squarefree d ∧ 1 < d ∧
      ChordPair n d C T S ∧ Selected n d C (chooseRow d T S) ∧
      ∀ p : ℕ, p.Prime → p ∣ d → Centered n d p 2 (both T S) := by
  obtain ⟨d,k,s,D,X,Y,f,u⟩ := squarefree_chord ok hNI L
  obtain ⟨C,T,t⟩ := u.all
  have nz : (d:ℤ) ≠ 0 := Int.natAbs_pos.mp (Nat.zero_lt_one.trans u.big)
  obtain ⟨H,S,j⟩ := secondary f nz
  have w := twin_of_rows t j
  exact ⟨d,T,S,max C H,k,s,by simpa using u.big,w,w.select,
    fun _ pr dv => pair_centered u t j pr dv⟩

#print axioms sharp_pair


end Port

end
end ThreeCubesResearch.HA
