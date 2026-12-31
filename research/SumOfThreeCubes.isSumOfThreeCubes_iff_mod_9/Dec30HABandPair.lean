import Dec30HABandUpper

/-! A pair with only its first row individually controlled exists at every admissible level. Allowing control of the second as well is equivalent to the signed theorem. -/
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


variable {S : ℕ → Vec}

theorem shared_two (f : ChordPair n d C T S) (y : Centered n d p 2 (both T S))
    (dp : 0 < d) : Shared n (both T S) 2 := by
  obtain ⟨D,A,l,v⟩ := y 0 (by decide)
  refine ⟨D,A,d,v.nz,dp,fun i h => ⟨y.row i h,?_⟩⟩
  intro r j
  let g := 1+d*r
  have gp : 0 < g := by omega
  have co : d.Coprime g := by simp [g,Nat.coprime_add_mul_left_right]
  have a : (g:ℤ) ∣ D*T g j-A j := by simpa [both] using (v.away g gp co j).symm.dvd
  by_cases hi : i=0
  · simpa [both,hi,g] using a
  have k : Cut d g g 1 :=
    ⟨mul_one _,gp,by decide,by simpa [Int.isCoprime_iff_nat_coprime] using co,0,by simp⟩
  have z := dvd_add (dvd_mul_of_dvd_right ((f.data g g 1 k).1 j).dvd D) a
  rw [show D*(S g j-T g j)+(D*T g j-A j) = D*S g j-A j by ring] at z
  simpa [both,hi,g] using z

def Partial (n : ℤ) (P : ℕ → ℕ → Vec) :=
  Shared n P 2 ∧ Covers n P 2 (Torus.scale 2) ∧ Mild n (P 0)

theorem partial_pair (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ P, Partial n P := by
  by_cases h : IsSumOfThreeCubes n
  · obtain ⟨P,a,b,c⟩ := (menu_iff n (by decide : 0 < 2)).mpr h
    exact ⟨P,a,b,c 0 (by decide)⟩
  obtain ⟨d,T,S,C,_,_,hd,w,_,y⟩ := sharp_pair ok h 0
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  exact ⟨both T S,shared_two w (y p pr dv) (by omega),full_two w _,by
    simpa [both] using first_mild w⟩

theorem recover_pair (a : Partial n P) (b : Mild n (P 1)) : IsSumOfThreeCubes n := by
  refine recover (by decide : 0 < 2) ⟨P,a.1,a.2.1,?_⟩
  intro i e
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · exact a.2.2
  exact b

theorem signed_pair :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
      ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
        ∃ P, Partial n P ∧ Mild n (P 1) := by
  constructor
  · intro f n h
    obtain ⟨P,a,b,c⟩ := (menu_iff n (by decide : 0 < 2)).mpr ((f n).mpr h)
    exact ⟨P,⟨a,b,c 0 (by decide)⟩,c 1 (by decide)⟩
  intro f n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun h => ?_⟩
  obtain ⟨_,a,b⟩ := f n h
  exact recover_pair a b

theorem quadratic (a : Partial n P) (h : ¬IsSumOfThreeCubes n) :
    ∃ B M : ℕ, 0 < B ∧ 0 < M ∧ ∃ C : ℤ, 0 < C ∧
    ∀ t : ℕ, ∀ X, Hit n (P 1) ((1+M*t)*B) X →
      (((1+M*t)*B:ℕ):ℤ)^2 ≤ C*(1+sz X) := by
  have v : ¬Mild n (P 1) := fun x => h (recover_pair a x)
  unfold Mild at v
  push Not at v
  exact v

#print axioms partial_pair
#print axioms signed_pair
#print axioms quadratic

end Band

end
end ThreeCubesResearch.HA
