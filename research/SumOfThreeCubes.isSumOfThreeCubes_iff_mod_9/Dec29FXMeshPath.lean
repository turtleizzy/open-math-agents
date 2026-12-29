import Dec29FXMeshSharp
import Dec29BlockModulus

/-! Upper and lower bounds along the block chain, assuming separated data. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride
open ThreeCubesResearch.Block (modulus)

theorem stretch (N : ℕ) : ∃ j ≥ N, 1 < modulus (8*j) ∧
    modulus j ^ 4 ≤ modulus (8*j) ∧
    ∀ i, j ≤ i → i < 8*j → modulus (i+1) ≤ 4*modulus i := by
  let j := 2^(4*N+1)
  have hl : 4*N+1 < j := Nat.lt_two_pow_self
  have large : 2^(8*j) ≤ modulus (8*j) :=
    Nat.le_of_dvd (Block.modulus_pos _) (Block.dyadic _)
  refine ⟨j,by omega,?_,?_,?_⟩
  · exact lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) large
  · apply le_trans (pow_le_pow_left₀ (by omega) (Block.upper j) 4)
    rw [←pow_mul,show 2*j*4=8*j by ring]
    exact large
  intro i low high
  have lg : 4*N+1 ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by decide) low
  have ug : Nat.log 2 i < 4*N+4 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [show 4*N+4=4*N+1+3 by omega,pow_add,mul_comm]
    exact high
  have tg : Block.target i ≤ 2 := by
    have hd : ¬4 ∣ Nat.log 2 i := by omega
    have t : 2^padicValNat 2 (Nat.log 2 i) ∣ Nat.log 2 i := pow_padicValNat_dvd
    unfold Block.target
    by_contra! bad
    exact hd ((show 4 ∣ 2^padicValNat 2 (Nat.log 2 i) from
      pow_dvd_pow 2 (show 2 ≤ padicValNat 2 (Nat.log 2 i) by omega)).trans t)
  have m : Block.mult i ≤ 2 := by unfold Block.mult;split <;> omega
  rw [Block.next,mul_comm 4]
  exact Nat.mul_le_mul_left _ (by omega)

variable {n D : ℤ} {X T : ℕ → Vec}

def regular (n D : ℤ) (X : ℕ → Vec) : Prop :=
  ∀ j, ∃ a b, Level (modulus j) n D a b (X j)

def path (X : ℕ → Vec) := ∀ j, congr (modulus j) (X (j+1)) (X j)

def follows (n : ℤ) (T X : ℕ → Vec) :=
  ∀ j, congr (modulus j) (T j) (X j) ∧ (modulus j:ℤ)^2 ∣ cube (T j)-n

theorem follows.path_of (h : follows n T X) (x : path X) : path T := by
  intro j i
  have d : (modulus j:ℤ) ∣ (modulus (j+1):ℤ) := by rw [Block.next,Nat.cast_mul];simp
  have a := d.trans ((h (j+1)).1 i)
  have b := x j i
  have c := (h j).1 i
  rw [show T (j+1) i-T j i =
    (T (j+1) i-X (j+1) i)+(X (j+1) i-X j i)-(T j i-X j i) by ring]
  exact dvd_sub (dvd_add a b) c

theorem upper_path (s : regular n D X) (x : path X) :
    ∃ T, follows n T X ∧ path T ∧ ∀ j,
      sz (T j)^3 ≤ 8*(3*C D)^3*(modulus j:ℤ)^4 := by
  choose a b h using s
  choose T g f t using fun j => short_level (h j)
  have l : follows n T X := fun j => ⟨g j,f j⟩
  exact ⟨T,l,l.path_of x,t⟩


theorem lower_path (s : regular n D X) (x : path X) (h : follows n T X) (N : ℕ) :
    ∃ j ≥ N, (modulus j:ℤ)^4 ≤ (cutoff D*sz (T j))^3 := by
  by_contra! bad
  obtain ⟨j,hj,big,long,ratio⟩ := stretch N
  have fixed (i : ℕ) (low : j ≤ i) (high : i ≤ 8*j) : T i=T j := by
    induction i,low using Nat.le_induction with
    | base => rfl
    | succ i t ih =>
      obtain ⟨a,b,level⟩ := s i
      have p : (modulus i:ℤ)^2 ∣ (modulus (i+1):ℤ)^2 := by
        rw [Block.next,Nat.cast_mul]
        exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
      have e := idle level (h i).1 (h i).2 (p.trans (h (i+1)).2) (h.path_of x i)
        (ratio i t high) (bad i (by omega)) (bad (i+1) (by omega))
      exact e.trans (ih (by omega))
  obtain ⟨a,b,level⟩ := s (8*j)
  have bound := frozen level (h _).1 big
  rw [fixed _ (by omega) le_rfl] at bound
  have hd := level.width
  have c : D ≤ cutoff D := by
    unfold cutoff cost
    linarith [sq_nonneg (C D)]
  have dc : D ≤ cutoff D ^ 2 := by
    exact c.trans (le_self_pow₀ (by omega) (by decide))
  have b0 : (modulus j:ℤ)^4 ≤ modulus (8*j) := by exact_mod_cast long
  have b1 := (bad j hj).trans_le b0
  have b2 := pow_lt_pow_left₀ b1
    (pow_nonneg (mul_nonneg (show 0 ≤ cutoff D by omega) (sz_nonneg _)) _)
    (by decide : (2:ℕ)≠0)
  have b3 := pow_le_pow_left₀ hd.le dc 3
  linarith [mul_le_mul_of_nonneg_right b3 (show 0 ≤ sz (T j)^6 from by positivity)]

#print axioms stretch
#print axioms upper_path
#print axioms lower_path

end ThreeCubesResearch.FX.Mesh
