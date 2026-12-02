import CubicGapInitial
import SquarefreeCubicSeparation

/-! An integral change of direction preserves primitivity and coprimality in
one fixed progression. The two relevant polynomials have opposite leading
coefficients and their constant coefficients do not cancel. -/
namespace ThreeCubesResearch.CubicGapChange

open CubicGapOrbit CubicGapReturn PrimeDenominatorForms Polynomial
open SquarefreeCubicSector (Cubic evaluate pullback evaluate_pullback)
open SquarefreeCubicSeparation (rationalPolynomial)

private theorem opposite_coprime {a b c d e f g : ℤ} (ha : a≠0)
    (hi : Irreducible (polynomial a b c d)) (const : d+g≠0) :
    IsCoprime (polynomial a b c d) (polynomial (-a) e f g) := by
  apply hi.coprime_iff_not_dvd.mpr
  intro h
  let P := polynomial a b c d
  let Q := polynomial (-a) e f g
  have dv : P∣P+Q := dvd_add (dvd_refl _) h
  have deg : P.natDegree=3 := by
    have nz : (a:ℚ)≠0 := by exact_mod_cast ha
    dsimp [P,polynomial]; compute_degree!
  have he : P+Q=C ((b+e:ℤ):ℚ)*X^2+C ((c+f:ℤ):ℚ)*X+C ((d+g:ℤ):ℚ) := by
    dsimp [P,Q,polynomial]; push_cast; simp only [map_neg,map_add]; ring
  have nz : P+Q≠0 := by
    intro zero
    have ev := congrArg (eval (0:ℚ)) zero
    rw [he] at ev
    norm_num at ev
    exact const (by exact_mod_cast ev)
  have small : (P+Q).natDegree≤2 := by rw [he]; compute_degree
  have := natDegree_le_of_dvd dv nz
  omega

/-- Common primes of the two cubic values are bounded by one fixed resultant
at all translates, independently of the translation parameter. -/
theorem common_bound {a b c d x y z w i j : ℤ} (nf : Nonvanishing a b c d)
    (det : x*j-y*i≠0) (endpoints : form a b c d x y+form a b c d z w≠0) :
    ∃ R : ℕ, 0<R ∧ ∀ k : ℤ, ∀ p : ℕ, (p:ℤ)∣form a b c d (x+k*i) (y+k*j) →
      (p:ℤ)∣form a b c d (z-k*i) (w-k*j) → p∣R := by
  let F : Cubic := ![a,b,c,d]
  let f := pullback F i j x y
  let g := pullback F (-i) (-j) z w
  have lead : f 0≠0 := nf i j (by by_contra! h; obtain ⟨rfl,rfl⟩ := h; simp at det)
  have irr : Irreducible (rationalPolynomial f) := by
    apply irred_of_nonzero lead
    intro k v hv
    change evaluate (pullback F i j x y) k v≠0
    rw [evaluate_pullback]
    apply nf
    by_contra! h
    exact (mul_ne_zero hv det) (show v*(x*j-y*i)=0 by linear_combination j*h.1-i*h.2)
  have neg : g 0= -(f 0) := by
    change form a b c d (-i) (-j)= -(form a b c d i j)
    dsimp [form]; ring
  have cp : IsCoprime (rationalPolynomial f) (rationalPolynomial g) := by
    unfold rationalPolynomial
    rw [neg]
    exact opposite_coprime lead irr endpoints
  obtain ⟨R,pos,bound⟩ := SquarefreeCubicSeparation.two_bound f g lead cp
  refine ⟨R,pos,?_⟩
  intro k p hp hq
  apply bound k 1 ⟨0,1,by ring⟩ p
  · change (p:ℤ)∣evaluate (pullback F i j x y) k 1
    rw [evaluate_pullback]
    change (p:ℤ)∣form a b c d (i*k+x*1) (j*k+y*1)
    simpa only [mul_one,add_comm,mul_comm] using hp
  · change (p:ℤ)∣evaluate (pullback F (-i) (-j) z w) k 1
    rw [evaluate_pullback]
    change (p:ℤ)∣form a b c d ((-i)*k+z*1) ((-j)*k+w*1)
    simpa only [mul_one,neg_mul,mul_neg,mul_comm,sub_eq_add_neg,add_comm] using hq

theorem shift_mod {M k : ℤ} (hk : M∣k) (x i : ℤ) : x+k*i ≡ x [ZMOD M] := by
  obtain ⟨r,rfl⟩ := hk
  exact Int.modEq_iff_dvd.mpr ⟨-r*i,by ring⟩

theorem shift_primitive {x y i j k : ℤ} (old : IsCoprime x y) (hk : x*j-y*i∣k) :
    IsCoprime (x+k*i) (y+k*j) := by
  apply preserve_pair old (shift_mod hk x i) (shift_mod hk y j)
  intro p _ hx hy
  have eq : (x+k*i)*j-(y+k*j)*i=x*j-y*i := by ring
  rw [←eq]
  exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)

theorem eventually_nonzero {a b c d : ℤ} (ha : a≠0) :
    ∃ H : ℤ, ∀ k : ℤ, H≤k → form a b c d k 1≠0 := by
  classical
  let f := CubicCancellation.cubic a b c d
  have deg : f.natDegree=3 := by dsimp [f,CubicCancellation.cubic]; compute_degree!
  have fn : f≠0 := by intro hz; simp [hz] at deg
  obtain ⟨B,hB⟩ := f.roots.toFinset.finite_toSet.bddAbove
  refine ⟨B+1,?_⟩
  intro k big hz
  have root : f.IsRoot k := by simpa [f,CubicCancellation.cubic,IsRoot,form] using hz
  have mem := Multiset.mem_toFinset.mpr ((mem_roots fn).mpr root)
  have le := hB mem
  omega

#print axioms common_bound
#print axioms shift_primitive
end ThreeCubesResearch.CubicGapChange
