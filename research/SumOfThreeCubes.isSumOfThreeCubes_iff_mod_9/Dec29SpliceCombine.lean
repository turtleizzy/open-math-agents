import Dec29SpliceSource
import Dec29SplicePick
import Dec29StrideCriterion

/-! Interpolation gives a coherent sequence with double precision and a cost from the supported part only. -/
namespace ThreeCubesResearch.Splice

open Stride

variable {n D E a b G B : ℤ} {X Y : Vec}

theorem scale (u : Weights D E G B a b) (x y : ℤ) :
    |a*x+b*y| ≤ (|E| *|x| +(|D| +1)*|y|) * (G*B^2) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right u.a_le (abs_nonneg x))
    (mul_le_mul_of_nonneg_right u.b_le (abs_nonneg y))).trans_eq (by ring)

theorem precision (p : Chord n D E X Y) (u : Weights D E G B a b) :
    (G*B)^2 ∣ cube (mix a b X Y) - n := by
  rw [p.value u.eq,mul_pow,mul_comm (G^2)]
  exact dvd_mul_of_dvd_left (mul_dvd_mul u.left (pow_dvd_pow_of_dvd u.right _)) _

theorem combine {L : ℕ} (P : Parts D.natAbs L) (p : Chord n D E X Y) (d : 1< D.natAbs) :
    ∃ T : ℕ → Vec, Coherent T ∧ (∀ j, (modulus j:ℤ)^2 ∣ cube (T j) - n) ∧
     ∀ j i, |T j i| ≤ (|E| *|X i| +(|D| +1)*|Y i|) * ((modulus j:ℤ)*P.B j) := by
  choose l r h using P.weight p.cop d
  have m (j : ℕ) : (modulus j:ℤ) = (P.G j:ℤ)*P.B j := by exact_mod_cast (P.eq j).symm
  refine ⟨fun j => mix (l j) (r j) X Y,?_,?_,?_⟩
  · intro j i
    obtain ⟨dg,be,bg⟩ := P.data p.cop j
    obtain ⟨sa,sb⟩ := (h j).delta (h (j+1)) dg be bg
      (Int.natCast_dvd_natCast.mpr (P.gd j)) (Int.natCast_dvd_natCast.mpr (P.bd j))
    rw [m]
    unfold mix
    rw [add_sub_add_comm,←sub_mul,←sub_mul]
    exact dvd_add (dvd_mul_of_dvd_left sa (X i)) (dvd_mul_of_dvd_left sb (Y i))
  · intro j
    rw [m]
    exact precision p (h j)
  · intro j i
    rw [m,mul_assoc (P.G j:ℤ),←sq]
    exact scale (h j) (X i) (Y i)

#print axioms combine

end ThreeCubesResearch.Splice
