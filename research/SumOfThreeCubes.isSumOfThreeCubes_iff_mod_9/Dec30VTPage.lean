import Dec30VTDictionary

/-! Prime indices carry valuation labels. Even indices at least four carry the test polynomials. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset
open scoped Classical

set_option maxHeartbeats 2100000

noncomputable section

variable {p i j a b : ℕ}

theorem assigned (S : Finset ℕ) : Coding dictionary S :=
  ⟨fun i _ => (properties i).1,fun i _ => (properties i).2.1,
   fun i _ => (properties i).2.2.2.1,fun _ _ _ _ h => coprime h⟩

def place (i : ℕ) := dictionary (2*i+4)

theorem distinct (h : i≠j) : IsCoprime (place i) (place j) :=
  coprime (by omega)

theorem different (i : ℕ) (h : p.Prime) : IsCoprime (place i) (dictionary p) := by
  apply coprime
  intro t
  have w : 2∣p := ⟨i+2,by omega⟩
  rcases (Nat.dvd_prime h).mp w with r|r <;> omega

theorem positive (i : ℕ) : 0<(place i).natDegree := (properties _).2.1

theorem defined (i : ℕ) : place i≠0 := nonzero (properties _).1

theorem clean (i : ℕ) : IsCoprime (place i) (derivative (place i)) :=
  (properties _).2.2.2.2

def width (i : ℕ) := 2*(place i).natDegree

def start (j : ℕ) := ∑ i∈range j, width i

theorem advance (j : ℕ) : start (j+1)=start j+width j := sum_range_succ _ _

theorem grows : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [advance,width]
  have i := positive j
  omega

theorem short (j : ℕ) : width j≤2*size (2*j+4) :=
  Nat.mul_le_mul_left _ (properties _).2.2.1

theorem place_for (i : ℕ) : ∃ j : ℕ, start j≤ i ∧ i < start (j+1) := by
  have h : ∃ j : ℕ, i < start (j+1) := ⟨i,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (grows.id_le _)⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  by_cases z : Nat.find h=0
  · rw [z]; simp [start]
  by_contra! u
  have q : i < start (Nat.find h-1+1) := by rw [Nat.sub_add_cancel (by omega)];exact u
  exact (Nat.find_min h (show Nat.find h-1<Nat.find h by omega)) q

def page (i : ℕ) := Classical.choose (place_for i)

theorem position (i : ℕ) : start (page i)≤ i ∧ i < start (page i+1) :=
  Classical.choose_spec (place_for i)

theorem left (i : ℕ) : page i≤ i := (grows.id_le _).trans (position i).1

theorem belongs (h : i<width j) : page (start j+i)=j := by
  let x := start j+i
  obtain ⟨u,v⟩ := position x
  have w : start j≤x := Nat.le_add_right _ _
  have z : x<start (j+1) := by rw [advance]; exact Nat.add_lt_add_left h _
  have a : page x<j+1 := grows.lt_iff_lt.mp (u.trans_lt z)
  have b : j<page x+1 := grows.lt_iff_lt.mp (w.trans_lt v)
  change page x=j
  omega

theorem spans (l : a≤b) :
    start a+2*(∑ i∈Ico a b, (place i).natDegree)=start b := by
  have w := sum_range_add_sum_Ico width l
  unfold width at w
  rw [←mul_sum _ _ (2:ℕ)] at w
  unfold start width
  simpa only [←mul_sum] using w

#print axioms assigned
#print axioms belongs
#print axioms spans

end

end ThreeCubesResearch.VT.Log
