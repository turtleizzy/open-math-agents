import Dec30HABandAllowance
import Dec30HABandPair

/-! A signed criterion with an arbitrary fixed exceptional exponent below one third. Two rows suffice in the known partial direction. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


theorem weak_recover (w : Shared n P m) (s : 0 < m) (h : Allowance n P m a b)
    (f : 3*a < b) (v : ∀ i < m, Mild n (P i)) : IsSumOfThreeCubes n := by
  by_contra no
  have nc : ∀ z : ℤ, z^3 ≠ n := by
    rintro z rfl
    exact no ⟨z,0,0,by simp⟩
  obtain ⟨M,p,mp,pr,y⟩ := common w s no
  exact excludes_weak y nc pr mp s (fun i h => (v i h).gentle mp pr) f h

theorem allowance_const (val : cube V=n) (s : 0 < m) (f : 3*a < b) :
    Allowance n (fun _ _ => V) m a b := by
  let C := 1+(sz V^(18*rate m a)).natAbs
  have cp : 0 < C := by omega
  refine ⟨C,cp,fun _ => ⟨∅,by simp [zero_pow (by omega : b≠0)],?_⟩⟩
  intro q p _ _
  refine ⟨0,s,V,⟨fun _ => by simp,by simp [val]⟩,?_⟩
  have b : sz V^(18*rate m a) ≤ (C:ℤ) := by omega
  apply b.trans
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast p))

theorem allowance_two {S : ℕ → Vec} (f : ChordPair n D C T S) (z : 3*a < b) :
    Allowance n (both T S) 2 a b := by
  refine ⟨C.natAbs^(18*rate 2 a),Nat.pow_pos (Int.natAbs_pos.mpr f.pos.ne'),
    fun _ => ⟨∅,by simp [zero_pow (by omega : b≠0)],?_⟩⟩
  intro q qp _ _
  by_cases e : FirstRegion D q
  · exact ⟨0,by decide,T q,⟨fun _ => by simp [both],f.first.precise q qp⟩,
      covered qp f.pos ((f.sizes qp).1 e) _⟩
  exact ⟨1,by decide,S q,⟨fun _ => by simp [both],f.second.precise q qp⟩,
    covered qp f.pos ((f.sizes qp).2 e) _⟩

def Relaxed (n : ℤ) (P : ℕ → ℕ → Vec) (a b : ℕ) :=
  Shared n P 2 ∧ Allowance n P 2 a b ∧ Mild n (P 0)

theorem complete_pair (u : IsSumOfThreeCubes n) (f : 3*a < b) :
    ∃ P, Relaxed n P a b ∧ Mild n (P 1) := by
  obtain ⟨x,y,z,e⟩ := u
  have val : cube ![x,y,z] = n := e.symm
  exact ⟨_,⟨same_const val 2,allowance_const val (by decide) f,mild_const val⟩,mild_const val⟩

theorem known (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (f : 3*a < b) :
    ∃ P, Relaxed n P a b := by
  by_cases h : IsSumOfThreeCubes n
  · obtain ⟨P,v,_⟩ := complete_pair h f
    exact ⟨P,v⟩
  obtain ⟨d,T,S,C,_,_,hd,w,_,y⟩ := sharp_pair ok h 0
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  exact ⟨both T S,shared_two w (y p pr dv) (by omega),allowance_two w f,by
    simpa [both] using first_mild w⟩

theorem signed_relaxed (f : 3*a < b) :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
      ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
        ∃ P, Relaxed n P a b ∧ Mild n (P 1) := by
  refine ⟨fun h n g => complete_pair ((h n).mpr g) f,?_⟩
  intro h n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun g => ?_⟩
  obtain ⟨P,⟨s,u,v⟩,w⟩ := h n g
  refine weak_recover s (by decide) u f ?_
  intro i e
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · exact v
  exact w

theorem signed_variable :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
      ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
        ∃ (m a b : ℕ) (P : ℕ → ℕ → Vec), 0 < m ∧ 3*a < b ∧ Shared n P m ∧ Allowance n P m a b ∧
          ∀ i < m, Mild n (P i) := by
  constructor
  · intro h n u
    obtain ⟨x,y,z,e⟩ := (h n).mpr u
    have val : cube ![x,y,z] = n := e.symm
    exact ⟨1,0,1,_,by decide,by decide,same_const val 1,
      allowance_const val (by decide) (by decide),fun _ _ => mild_const val⟩
  intro h n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun g => ?_⟩
  obtain ⟨_,_,_,_,s,v,w,f,u⟩ := h n g
  exact weak_recover w s f v u

#print axioms known
#print axioms signed_relaxed
#print axioms signed_variable

end Band

end
end ThreeCubesResearch.HA
