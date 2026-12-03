import Mathlib

/-! Exact simultaneous avoidance of the subgroup at infinity for three
collinear marks, including the case of two individually marked primes. -/
namespace ThreeCubesResearch.CollinearMarkClearing

abbrev Orders := Fin 3 → Finset ℕ
abbrev Coeffs := Fin 3 → ℤ

def affine (a : Coeffs) : Prop := a 0+a 1+a 2=1

def difference (a : Coeffs) (i : Fin 3) : ℤ := a (i+1)-a (i+2)

def clears (O : Orders) (a : Coeffs) : Prop :=
  ∀ i r, r ∈ O i → ¬(r:ℤ) ∣ difference a i

/-- Points in this group are already taken modulo the subgroup at infinity,
with the bad mark as local origin. -/
theorem reduced_combination {G : Type*} [AddCommGroup G] (P : Fin 3 → G) (i : Fin 3)
    (bad : P i=0) (collinear : P 0+P 1+P 2=0) (a : Coeffs) :
    a 0 • P 0 + a 1 • P 1 + a 2 • P 2 ≠ 0 ↔
      ¬(addOrderOf (P (i+1)) : ℤ) ∣ difference a i := by
  have e : a 0 • P 0 + a 1 • P 1 + a 2 • P 2 = difference a i • P (i+1) := by
    fin_cases i
    · change P 0=0 at bad
      have t : P 2= -P 1 := by rw [bad,zero_add] at collinear; exact eq_neg_of_add_eq_zero_left (add_comm (P 1) (P 2) ▸ collinear)
      change _ = (a 1-a 2) • P 1
      rw [bad,t,sub_zsmul,zsmul_zero,zsmul_neg,zero_add]
    · change P 1=0 at bad
      have t : P 0= -P 2 := by rw [bad,add_zero] at collinear; exact eq_neg_of_add_eq_zero_left collinear
      change _ = (a 2-a 0) • P 2
      rw [bad,t,sub_zsmul,zsmul_zero,zsmul_neg,add_zero]
      abel
    · change P 2=0 at bad
      have t : P 1= -P 0 := by rw [bad,add_zero] at collinear; exact eq_neg_of_add_eq_zero_left (add_comm (P 0) (P 1) ▸ collinear)
      change _ = (a 0-a 1) • P 0
      rw [bad,t,sub_zsmul,zsmul_zero,zsmul_neg,add_zero]
  rw [e,addOrderOf_dvd_iff_zsmul_eq_zero]

/-- For distinct i,j this assigns −1,0,2, with respective opposite
absolute differences 2,3,1. -/
def smallCoeffs (i j k : Fin 3) : ℤ := if k=i then -1 else if k=j then 0 else 2

private theorem small_table : ∀ i j : Fin 3, i≠j → affine (smallCoeffs i j) ∧
    ∀ k, (difference (smallCoeffs i j) k).natAbs =
      (if k=i then 2 else if k=j then 3 else 1) := by unfold affine; decide

theorem bounded_clearing {O : Orders} (orders : ∀ i r, r∈O i → 2 ≤ r) {i j : Fin 3}
    (different : i≠j) (two : 2∉O i) (three : 3∉O j) :
    affine (smallCoeffs i j) ∧ clears O (smallCoeffs i j) := by
  obtain ⟨sum,table⟩ := small_table i j different
  refine ⟨sum,?_⟩
  intro k r mem dv
  have hd := Int.natCast_dvd.mp dv
  rw [table] at hd
  have lo := orders k r mem
  split_ifs at hd with e t
  · subst k
    have eq : r=2 := le_antisymm (Nat.le_of_dvd (by decide) hd) lo
    exact two (eq ▸ mem)
  · subst k
    have hi := Nat.le_of_dvd (by decide : 0<3) hd
    interval_cases r <;> simp_all
  · have := Nat.le_of_dvd (by decide : 0<1) hd
    omega

private theorem even_collision (a : Coeffs) : ∃ i, (2:ℤ) ∣ difference a i := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change ¬(2:ℤ) ∣ a 1-a 2 at h0
  change ¬(2:ℤ) ∣ a 2-a 0 at h1
  change ¬(2:ℤ) ∣ a 0-a 1 at h2
  omega

private theorem three_collision (a : Coeffs) (sum : affine a) : ∃ i, (3:ℤ) ∣ difference a i := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change ¬(3:ℤ) ∣ a 1-a 2 at h0
  change ¬(3:ℤ) ∣ a 2-a 0 at h1
  change ¬(3:ℤ) ∣ a 0-a 1 at h2
  unfold affine at sum
  let u := (a 1-a 2)/3
  have cases : a 1-a 2=3*u ∨ a 1-a 2=3*u+1 ∨ a 1-a 2=3*u+2 := by dsimp [u]; omega
  rcases cases with e|e|e
  · exact h0 ⟨u,by omega⟩
  · exact h1 ⟨u+a 2,by omega⟩
  · exact h2 ⟨u+1-a 1,by omega⟩

private theorem necessary {O : Orders} {a : Coeffs} (sum : affine a) (clear : clears O a) :
    ∃ i j, 2∉O i ∧ 3∉O j ∧ (i=j → 6∉O i) := by
  obtain ⟨i,di⟩ := even_collision a
  obtain ⟨j,dj⟩ := three_collision a sum
  refine ⟨i,j,fun h => clear i 2 h di,fun h => clear j 3 h dj,?_⟩
  rintro rfl mem
  exact clear i 6 mem (by norm_num at di dj ⊢; omega)

/-- This modulus ignores every order divisible by three, since the two
non-designated differences in the construction are units at three. -/
def commonModulus (O : Orders) : ℕ :=
  ((Finset.univ.biUnion O).filter (fun r => ¬3 ∣ r)).lcm id

private theorem modulus_properties (O : Orders) :
    ¬3 ∣ commonModulus O ∧ ∀ i r, r∈O i → ¬3 ∣ r → r ∣ commonModulus O := by
  let S := (Finset.univ.biUnion O).filter (fun r => ¬ 3 ∣ r)
  change ¬3 ∣ S.lcm id ∧ _
  constructor
  · intro h
    have div := h.trans (Finset.lcm_dvd_prod S id)
    obtain ⟨r,mem,divr⟩ := ((show Prime (3:ℕ) from Nat.prime_three.prime).dvd_finsetProd_iff id).mp div
    exact (Finset.mem_filter.mp mem).2 divr
  · intro i r mem non3
    apply Finset.dvd_lcm (f:=id)
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩,non3⟩

private def commonCoeffs (i : Fin 3) (S : ℤ) (k : Fin 3) : ℤ :=
  if k=i then 1-2*S else if k=i+1 then S-3 else S+3

private theorem common_table (i : Fin 3) (S : ℤ) :
    affine (commonCoeffs i S) ∧ ∀ k, difference (commonCoeffs i S) k =
      if k=i then -6 else if k=i+1 then 3*S+2 else 4-3*S := by
  constructor
  · fin_cases i <;> simp +decide [affine,commonCoeffs] <;> ring
  · intro k
    fin_cases i <;> fin_cases k <;> simp +decide [commonCoeffs,difference] <;> ring

private theorem common_avoid {r : ℕ} {L : ℤ} (lo : 2 ≤ r) (one : L%3=1)
    (div : ¬3 ∣ r → (r:ℤ) ∣ L) : ¬(r:ℤ) ∣ 2*L+3 ∧ ¬(r:ℤ) ∣ 3-2*L := by
  by_cases dr : 3 ∣ r
  · have d3 : (3:ℤ) ∣ r := by exact_mod_cast dr
    exact ⟨fun h => by have := d3.trans h; omega,fun h => by have := d3.trans h; omega⟩
  · have dL := (div dr).mul_left 2
    have n3 : ¬(r:ℤ) ∣ 3 := by
      intro h
      have h' : r ∣ 3 := by exact_mod_cast h
      have le := Nat.le_of_dvd (by decide : 0<3) h'
      interval_cases r <;> simp_all
    constructor
    · intro h
      exact n3 (by simpa using dvd_sub h dL)
    · intro h
      exact n3 (by simpa using dvd_add h dL)

private theorem same_collision {O : Orders} (orders : ∀ i r, r∈O i → 2 ≤ r) {i : Fin 3}
    (two : 2∉O i) (three : 3∉O i) (six : 6∉O i) :
    ∃ a, affine a ∧ clears O a := by
  obtain ⟨n3,all⟩ := modulus_properties O
  let N : ℤ := commonModulus O
  let L := if N%3=1 then N else -N
  have not3 : ¬(3:ℤ) ∣ N := by dsimp [N]; exact_mod_cast n3
  have one : L%3=1 := by dsimp [L]; split_ifs <;> omega
  let S := (1+2*L)/3
  have center : 3*S=1+2*L := by dsimp [S]; omega
  obtain ⟨sum,table⟩ := common_table i S
  refine ⟨_,sum,?_⟩
  intro k r mem h
  have lo := orders k r mem
  rw [table] at h
  split_ifs at h with same next
  · subst k
    have h6 : r ∣ 6 := by simpa using Int.natCast_dvd.mp h
    have hi := Nat.le_of_dvd (by decide : 0<6) h6
    interval_cases r <;> simp_all
  all_goals
    have div : ¬3 ∣ r → (r:ℤ) ∣ L := by
      intro non3
      have dN : (r:ℤ) ∣ N := by dsimp [N]; exact_mod_cast all k r mem non3
      dsimp [L]
      split_ifs <;> simp_all
    obtain ⟨plus,minus⟩ := common_avoid lo one div
    rw [center] at h
    first | (apply plus; convert h using 1; omega) | (apply minus; convert h using 1; omega)

/-- Arbitrary finite collections of local residue orders. -/
theorem simultaneous_criterion {O : Orders} (orders : ∀ i r, r∈O i → 2 ≤ r) :
    (∃ a, affine a ∧ clears O a) ↔ ∃ i j, 2∉O i ∧ 3∉O j ∧ (i=j → 6∉O i) := by
  constructor
  · rintro ⟨a,sum,cl⟩
    exact necessary sum cl
  · rintro ⟨i,j,two,three,six⟩
    by_cases e : i=j
    · subst j
      exact same_collision orders two three (six rfl)
    · exact ⟨_,bounded_clearing orders e two three⟩

def twoPrimeOrders (r s : ℕ) (t : Finset ℕ) : Orders := ![{r},{s},t]

/-- A point clearing the two prime marks and all selected primes of the
third mark can be found among the six permutations of (0,2,−1). -/
theorem bounded_two_prime_marks {r s : ℕ} {t : Finset ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ht : ∀ z ∈ t, 2 ≤ z) (two : ¬(r=2 ∧ s=2 ∧ 2∈t)) (three : ¬(r=3 ∧ s=3 ∧ 3∈t)) :
    ∃ i j, i≠j ∧ affine (smallCoeffs i j) ∧ clears (twoPrimeOrders r s t) (smallCoeffs i j) := by
  have ord : ∀ i z, z∈twoPrimeOrders r s t i → 2 ≤ z := by
    intro i z
    fin_cases i <;> simp_all [twoPrimeOrders]
  have pair : ∃ i j : Fin 3, i≠j ∧ 2∉twoPrimeOrders r s t i ∧ 3∉twoPrimeOrders r s t j := by
    by_cases r2 : r=2
    · by_cases s2 : s=2
      · exact ⟨2,0,by decide,by simpa [twoPrimeOrders,r2,s2] using two,by simp [twoPrimeOrders,r2]⟩
      · exact ⟨1,0,by decide,by simpa [twoPrimeOrders, eq_comm] using s2,by simp [twoPrimeOrders,r2]⟩
    · by_cases s3 : s=3
      · by_cases r3 : r=3
        · exact ⟨0,2,by decide,by simp [twoPrimeOrders,r3],by simpa [twoPrimeOrders,r3,s3] using three⟩
        · exact ⟨1,0,by decide,by simp [twoPrimeOrders,s3],by simpa [twoPrimeOrders,eq_comm] using r3⟩
      · exact ⟨0,1,by decide,by simpa [twoPrimeOrders,eq_comm] using r2,by simpa [twoPrimeOrders,eq_comm] using s3⟩
  obtain ⟨i,j,ij,hi,hj⟩ := pair
  exact ⟨i,j,ij,bounded_clearing ord ij hi hj⟩


/-- Only simultaneous order two or simultaneous order three can obstruct
bounded coefficients if two marks each carry one selected prime. The third
mark may carry arbitrarily many selected primes. -/
theorem two_prime_marks {r s : ℕ} {t : Finset ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ht : ∀ z ∈ t, 2 ≤ z) :
    (∃ a, affine a ∧ clears (twoPrimeOrders r s t) a) ↔
      (¬(r=2 ∧ s=2 ∧ 2∈t)) ∧ (¬(r=3 ∧ s=3 ∧ 3∈t)) := by
  constructor
  · rintro ⟨a,ha,cl⟩
    obtain ⟨i,j,two,three,-⟩ := necessary ha cl
    constructor
    · rintro ⟨rfl,rfl,m⟩
      fin_cases i <;> simp_all [twoPrimeOrders]
    · rintro ⟨rfl,rfl,m⟩
      fin_cases j <;> simp_all [twoPrimeOrders]
  · rintro ⟨two,three⟩
    obtain ⟨i,j,_,ha,hc⟩ := bounded_two_prime_marks hr hs ht two three
    exact ⟨_,ha,hc⟩

#print axioms reduced_combination
#print axioms bounded_clearing
#print axioms simultaneous_criterion
#print axioms bounded_two_prime_marks
#print axioms two_prime_marks
end ThreeCubesResearch.CollinearMarkClearing
