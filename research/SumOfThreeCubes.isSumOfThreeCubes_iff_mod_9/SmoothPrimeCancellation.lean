import PrimitiveCubeCounts

/-! Counts of solutions to a ternary sum-of-cubes congruence at primes other than three. -/
namespace ThreeCubesResearch.SmoothPrimeCancellation
open CancellationCounts

variable {p : ℕ} [Fact p.Prime]

def shift {R : Type*} [CommRing R] (p r t : R) : R :=
  3*r^2*t+3*p*r*t^2+p^2*t^3

theorem shift_perm (notThree : p ≠ 3) (k r : ℕ) (unitDigit : ¬p∣r) :
    Function.Bijective (shift (p:ZMod (p^k)) (r:ZMod (p^k))) := by
  have hp : Nat.Prime p := Fact.out
  have primeToThree : ¬p∣3 := fun h => notThree ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  apply (Finite.injective_iff_bijective).mp
  intro x y eq
  let A : ZMod (p^k) := 3*r*(x+y)+p*(x^2+x*y+y^2)
  let b : ℕ := 3*r^2+p*A.val
  have hb : ¬p∣b := by
    intro bad
    have nondiv := hp.not_dvd_mul primeToThree (hp.not_dvd_mul unitDigit unitDigit)
    apply nondiv
    rw [←pow_two]
    exact (Nat.dvd_add_left (dvd_mul_right p A.val)).mp bad
  have cop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb).symm.pow_right k
  have un := (ZMod.isUnit_iff_coprime b (p^k)).mpr cop
  have val : (b:ZMod (p^k))=3*(r:ZMod (p^k))^2+p*A := by simp [b]
  rw [val] at un
  apply sub_eq_zero.mp
  apply un.mul_right_cancel
  simp only [zero_mul]
  dsimp only [A]
  unfold shift at eq
  linear_combination eq

def level (d : V p) (x : Fin 3 → ℤ) : ℤ :=
  ∑ i, shift (p:ℤ) ((d i).val:ℤ) (x i)

theorem fiber (notThree : p ≠ 3) (k : ℕ) (d : V p) (good : d≠0) (n : ℤ) :
    (∑ t : V (p^k), if level d (fun i => (t i).val) ≡ n [ZMOD ((p^k:ℕ):ℤ)]
      then 1 else 0 : ℕ) = (p^k)^2 := by
  have ex : ∃ i, d i ≠ 0 := by simpa [funext_iff] using good
  obtain ⟨i, hi⟩ := ex
  have nd : ¬p∣(d i).val := by
    intro hd
    have hpos : (d i).val≠0 := fun h => hi (Fin.ext h)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hd
    exact (d i).isLt.not_ge hle
  have cond (x : V (p^k)) : level d (fun i => (x i).val) ≡ n [ZMOD ((p^k:ℕ):ℤ)] ↔
      (∑ i,shift (p:ZMod (p^k)) ((d i).val:ZMod (p^k)) ((x i).val:ZMod (p^k)))=(n:ZMod (p^k)) := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simp [level,shift]
  simp_rw [cond]
  exact PrimitiveCubeCounts.fiber _ (fun j => shift (p:ZMod (p^k)) ((d j).val:ZMod (p^k)))
    i (shift_perm notThree k _ nd) _

def rowCount (d : V p) (m : ℕ) (n : ℤ) : ℕ :=
  ∑ t : V m, if sumCubes (fun i => (d i).val + (p:ℤ)*(t i).val) ≡ n [ZMOD ((p:ℤ)*(m:ℤ))]
    then 1 else 0

def primitiveRows (p : ℕ) [NeZero p] (n : ℤ) : ℕ :=
  ∑ d : V p, if d ≠ 0 ∧ sumCubes (fun i => (d i).val) ≡ n [ZMOD (p:ℤ)] then 1 else 0

theorem count_parts (m : ℕ) (n : ℤ) : count (m*p) n = ∑ d : V p, rowCount d m n := by
  unfold count rowCount
  rw [digit_sum m p (fun x => if sumCubes (fun i => (x i:ℤ)) ≡ n [ZMOD (↑(m*p):ℤ)] then 1 else 0)]
  simp [Nat.cast_mul,mul_comm (m:ℤ) (p:ℤ)]

private theorem expand (d : V p) (x : Fin 3 → ℤ) :
    sumCubes (fun i => (d i).val + (p:ℤ)*x i) =
      sumCubes (fun i => (d i).val) + p*level d x := by
  simp only [sumCubes,level,shift,Fin.sum_univ_three]
  ring

private theorem cancel_mod {a q u v s : ℤ} (ha : a≠0) :
    s+a*u ≡ s+a*v [ZMOD a*q] ↔ u ≡ v [ZMOD q] := by
  simp only [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨z,eq⟩
    exact ⟨z, mul_left_cancel₀ ha (by linear_combination eq)⟩
  · rintro ⟨z,eq⟩
    exact ⟨z,by linear_combination a*eq⟩

theorem primitive_row (notThree : p ≠ 3) (k : ℕ) (n : ℤ) (d : V p) (good : d≠0) :
    rowCount d (p^k) n =
      if sumCubes (fun i => (d i).val) ≡ n [ZMOD (p:ℤ)] then (p^k)^2 else 0 := by
  let s := sumCubes (fun i => (d i).val)
  by_cases low : s ≡ n [ZMOD (p:ℤ)]
  · rw [if_pos low]
    obtain ⟨c,ec⟩ := Int.modEq_iff_dvd.mp low
    have val : n=s+p*c := by linarith
    have cond (x : Fin 3 → ℤ) : sumCubes (fun i => (d i).val+(p:ℤ)*x i) ≡ n [ZMOD (p:ℤ)*((p^k:ℕ):ℤ)] ↔
        level d x ≡ c [ZMOD ((p^k:ℕ):ℤ)] := by
      rw [expand,val]
      exact cancel_mod (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
    unfold rowCount
    simp_rw [cond]
    exact fiber notThree k d good c
  · rw [if_neg low]
    apply Finset.sum_eq_zero
    intro t _
    apply if_neg
    intro hh
    have smaller := hh.of_mul_right ((p^k:ℕ):ℤ)
    apply low
    apply Int.ModEq.trans _ smaller
    rw [expand]
    exact Int.modEq_iff_dvd.mpr ⟨level d _,by dsimp [s]; ring⟩

theorem all_rows (notThree : p ≠ 3) (k : ℕ) (n : ℤ) :
    count (p^k*p) n = rowCount (0:V p) (p^k) n + (p^k)^2*primitiveRows p n := by
  rw [count_parts]
  have each (d : V p) : rowCount d (p^k) n = (if d=0 then rowCount (0:V p) (p^k) n else 0) +
      (p^k)^2*(if d≠0 ∧ sumCubes (fun i => (d i).val) ≡ n [ZMOD (p:ℤ)] then 1 else 0) := by
    by_cases z : d=0
    · subst d; simp
    · rw [primitive_row notThree k n d z]
      by_cases low : sumCubes (fun i => (d i).val) ≡ n [ZMOD (p:ℤ)] <;> simp [z,low]
  rw [Finset.sum_congr rfl (fun d _ => each d)]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp [primitiveRows]

#print axioms shift_perm
#print axioms fiber
#print axioms all_rows
end ThreeCubesResearch.SmoothPrimeCancellation
