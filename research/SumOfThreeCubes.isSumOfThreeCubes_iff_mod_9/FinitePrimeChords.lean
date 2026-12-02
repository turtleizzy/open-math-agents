import CubicPath
import SecantDirections
import PairSumFields

/-! For two distinct prime denominators on an unrepresented level, the
ordinary chord is finite. Removing homogeneous content from that point
gives a bound in terms of any lower bound on rational denominators. -/
namespace ThreeCubesResearch.FinitePrimeChords
open CubicPath CubeDescentFamily SecantRepulsion SumOfThreeCubes

def pack (P : Vector) (d : ℤ) : Point ℤ := ![P 0,P 1,P 2,d]

theorem primitive_coord {m d : ℤ} {P : Vector} (no : ¬IsSumOfThreeCubes m)
    (dn : d≠0) (hp : total P=m*d^3) : ∃i : Fin 3,¬d∣P i := by
  by_contra! all
  choose R hR using all
  refine no ⟨R 0,R 1,R 2,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 dn)
  simp only [total,hR] at hp
  linear_combination -hp

theorem finite {m d e : ℤ} {P Q : Vector} (no : ¬IsSumOfThreeCubes m)
    (dn : d≠0) (en : e≠0) (cop : IsCoprime d e)
    (hp : total P=m*d^3) (hq : total Q=m*e^3) : chord m (pack P d) (pack Q e) 3≠0 := by
  obtain ⟨i,hi⟩ := primitive_coord no dn hp
  have nz := SecantDirections.nonzero (PairSumFields.no_rational_cube no) dn en hp hq i
    (fun h => hi (cop.dvd_of_dvd_mul_left h))
  have id := polar_difference hp hq
  intro z
  apply nz
  change mixed m Q P e d*d-mixed m P Q d e*e=0 at z
  linear_combination id+3*d*e*z

theorem after_cancellation {m g δ : ℤ} {R : Point ℤ} (gp : 0<g) (finite : R 3≠0)
    (on : On m R) (content : ∀i,g∣R i) (least : LeastDenominator m δ) :
    ∃T : Point ℤ,(∀i,R i=g*T i) ∧ T 3≠0 ∧ On m T ∧ δ*g≤|R 3| := by
  choose T hT using content
  have nz : T 3≠0 := fun eq => finite (by rw [hT 3,eq,mul_zero])
  have onT : On m T := by
    dsimp [On] at on ⊢
    simp only [hT] at on
    apply mul_left_cancel₀ (pow_ne_zero 3 gp.ne')
    linear_combination on
  have lb := least (![T 0,T 1,T 2]) (T 3) nz onT
  refine ⟨T,hT,nz,onT,?_⟩
  rw [hT 3,abs_mul,abs_of_pos gp,mul_comm]
  exact mul_le_mul_of_nonneg_left lb gp.le

theorem two {m : ℤ} (no : ¬IsSumOfThreeCubes m) : LeastDenominator m 2 := by
  intro P s sn eq
  by_contra! small
  have h : s=1 ∨ s= -1 := by
    rcases le_or_gt 0 s with hs|hs
    · rw [abs_of_nonneg hs] at small;omega
    · rw [abs_of_neg hs] at small;omega
  rcases h with rfl|rfl
  · exact no ⟨P 0,P 1,P 2,by simpa [total] using eq.symm⟩
  · refine no ⟨-P 0,-P 1,-P 2,?_⟩
    dsimp [total] at eq
    linear_combination eq

#print axioms finite
#print axioms after_cancellation
#print axioms two
end ThreeCubesResearch.FinitePrimeChords
