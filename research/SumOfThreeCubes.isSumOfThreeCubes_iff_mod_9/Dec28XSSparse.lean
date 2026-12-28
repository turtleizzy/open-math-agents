import Dec28XSArithmetic

/-!
Uniform finite bounds for a Hadamard-lacunary set of integer exponents.
The parameter C controls the reciprocal relative gap.
-/
namespace ThreeCubesResearch.XS.Sparse

open Finset

structure Gap (S : Set ℕ) (C : ℕ) : Prop where
  pos : 1 ≤ C
  wide : ∀ x ∈ S, ∀ y ∈ S, x<y → y+C*x ≤ C*y

def Over (S : Set ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x∈S

variable {S : Set ℕ} {C T a x y r : ℕ} {l : List ℕ}

noncomputable def bin (S : Set ℕ) (T a : ℕ) : Finset ℕ := by
  classical
  exact (range (2*a+1)).filter (fun x => x ∈ S ∧ a ≤ T*x)

theorem in_bin : x ∈ bin S T a ↔ x∈S ∧ x≤2*a ∧ a≤T*x := by
  classical
  simp [bin,and_assoc,and_left_comm,and_comm]

theorem Gap.spread (g : Gap S C) (hx : x∈bin S T a) (hy : y∈bin S T a)
    (e : C*T*x/a=C*T*y/a) (hlt : x<y) : False := by
  obtain ⟨sx,_,_⟩ := in_bin.mp hx
  obtain ⟨sy,uy,ly⟩ := in_bin.mp hy
  have p : 0<a := by omega
  have h := Nat.mul_le_mul_left T (g.wide x sx y sy hlt)
  have f : a+C*T*x ≤ C*T*y := by
    nlinarith only [h,ly]
  have u := Nat.mul_div_le (C*T*x) a
  have v := Nat.lt_mul_div_succ (C*T*y) p
  rw [←e] at v
  nlinarith only [u,v,f]

theorem Gap.bin_card (g : Gap S C) (T a : ℕ) : (bin S T a).card ≤ 2*C*T+1 := by
  rw [←card_range (2*C*T+1)]
  apply card_le_card_of_injOn (fun x => C*T*x/a)
  · intro x hx
    rw [mem_coe,mem_range]
    by_cases h : a=0
    · simp [h]
    rw [Nat.div_lt_iff_lt_mul (by omega : 0<a)]
    have le := Nat.mul_le_mul_left (C*T) (in_bin.mp hx).2.1
    nlinarith [show 0<a by omega]
  · intro x hx y hy e
    rcases lt_trichotomy x y with h|h|h
    · exact (g.spread hx hy e h).elim
    · exact h
    · exact (g.spread hy hx e.symm h).elim

theorem Over.remove (h : Over S l) (x : ℕ) : Over S (l.erase x) :=
  fun y hy => h y (List.mem_of_mem_erase hy)

theorem sum_split (h : x ∈ l) : l.sum=x+(l.erase x).sum :=
  (List.perm_cons_erase h).sum_eq

theorem some_large {A B : ℕ} (p : 0<l.sum) (h : l.length ≤ r)
    (le : A ≤ B*l.sum) : ∃ t ∈ l, A ≤ B*r*t := by
  obtain ⟨m,hm,top⟩ : ∃ m ∈ l, ∀ t ∈ l, t≤m := by
    cases hl : l.max? with
    | none =>
      have : l=[] := by simpa using hl
      simp [this] at p
    | some m => exact ⟨m,List.max?_eq_some_iff.mp hl⟩
  refine ⟨m,hm,?_⟩
  have bound : l.sum ≤ l.length*m := by simpa using l.sum_le_card_nsmul m top
  rw [mul_assoc]
  exact le.trans (Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ h)))

theorem sum_ge (h : x ∈ l) : x ≤ l.sum := by
  rw [sum_split h]
  omega

theorem bin_max (h : Over S l) (n : l.length ≤ r) (ne : l≠[]) :
    ∃ m ∈ l, m ∈ bin S r l.sum := by
  by_cases p : 0<l.sum
  · obtain ⟨m,hm,hb⟩ := some_large (A:=l.sum) (B:=1) p n (by omega)
    rw [one_mul] at hb
    exact ⟨m,hm,in_bin.mpr ⟨h _ hm,by have := sum_ge hm; omega,hb⟩⟩
  · obtain ⟨m,hm⟩ := l.exists_mem_of_ne_nil ne
    have := sum_ge hm
    exact ⟨m,hm,in_bin.mpr ⟨h _ hm,by omega,by omega⟩⟩

#print axioms Gap.bin_card
end ThreeCubesResearch.XS.Sparse
