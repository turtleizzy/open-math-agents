import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Integer computations for the constant terms of the five relevant even
classical modular polynomials. The cyclic-kernel interpretations of the input
polynomials and Hecke composition are supplied in the accompanying note. -/
namespace ThreeCubesResearch.EvenCyclicTotalConstants
open Polynomial

def phi2 {R : Type*} [CommRing R] (x y : R) : R :=
  x^3+y^3-x^2*y^2+1488*(x^2*y+x*y^2)-162000*(x^2+y^2)+40773375*x*y+
    8748000000*(x+y)-157464000000000

def phi3 {R : Type*} [CommRing R] (x y : R) : R :=
  x^4+y^4-x^3*y^3+2232*(x^3*y^2+x^2*y^3)-1069956*(x^3*y+x*y^3)+
    36864000*(x^3+y^3)+2587918086*x^2*y^2+8900222976000*(x^2*y+x*y^2)+
    452984832000000*(x^2+y^2)-770845966336000000*x*y+
    1855425871872000000000*(x+y)

def base4 {R : Type*} [CommRing R] (y : R) : R := y^2-2835810000*y+6549518250000

def f2 {R : Type*} [CommRing R] (y : R) := (y-54000)^3
def f4 {R : Type*} [CommRing R] (y : R) := base4 y ^3
def f6 {R : Type*} [CommRing R] (y : R) := phi3 54000 y ^3

theorem prime_specializations {R : Type*} [CommRing R] (y : R) :
    phi2 0 y=f2 y ∧ phi3 y 0=y*(y+12288000)^3 ∧ phi2 54000 y=y*base4 y := by
  unfold phi2 phi3 f2 base4; exact ⟨by ring,by ring,by ring⟩

/-- At the special second modular argument zero the degree-four resultant can
be evaluated on just the two distinct roots. The identity includes signs and
multiplicities even for odd degree of the first polynomial. -/
theorem cubic_resultant (f : ℤ[X]) :
    f.resultant (phi3 X 0) f.natDegree 4=f.eval 0 * f.eval (-12288000)^3 := by
  let r : ℤ := -12288000
  let l : ℤ[X] := X-C r
  have h (a : ℤ) : (X-C a : ℤ[X]).natDegree=1 := natDegree_X_sub_C a
  have hl : l.natDegree=1 := h r
  have hl3 : (l^3).natDegree=3 := by rw [natDegree_pow,hl]
  have he : phi3 (X : ℤ[X]) 0=X*l^3 := by rw [(prime_specializations X).2.1]; simp [l,r]
  have hm := resultant_mul_right f (X : ℤ[X]) (l^3) f.natDegree le_rfl
  rw [natDegree_X,hl3] at hm
  rw [he,show (4:ℕ)=1+3 by decide,hm]
  have hx : f.resultant X f.natDegree 1=(-1)^f.natDegree*f.eval 0 := by
    have hX : (X:ℤ[X])-C (0:ℤ)=X := by simp
    rw [←hX]
    exact resultant_X_sub_C_right f f.natDegree 0 le_rfl
  have hp := resultant_X_sub_C_pow_right f r f.natDegree 3 le_rfl
  rw [hx,hp,pow_mul]
  change (-1:ℤ)^f.natDegree*f.eval 0*(((-1:ℤ)^f.natDegree)^3*f.eval r^3)=_
  have sign : ((-1:ℤ)^f.natDegree)^4=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  linear_combination (f.eval 0*f.eval r^3)*sign

def heckeConstant (N : ℕ) : ℤ := match N with
  | 2 => f2 0
  | 4 => f4 0
  | 6 => f6 0
  | 12 => f4 0 * f4 (-12288000)^3
  | 18 => (f6 0 * f6 (-12288000)^3) / f2 0 ^4
  | _ => 0

theorem composite_resultants :
    (f4 X : ℤ[X]).resultant (phi3 X 0) (f4 X : ℤ[X]).natDegree 4=heckeConstant 12 ∧
    (f6 X : ℤ[X]).resultant (phi3 X 0) (f6 X : ℤ[X]).natDegree 4=
      heckeConstant 18*f2 0^4 := by
  constructor <;> rw [cubic_resultant] <;>
    norm_num [heckeConstant,f2,f4,base4,f6,phi3,eval_add,eval_sub,eval_mul,eval_pow]

def factorTable : ℕ → List (ℕ × ℕ)
  | 2 => [(2,12),(3,9),(5,9)]
  | 4 => [(2,12),(3,27),(5,18),(11,9)]
  | 6 => [(2,48),(3,18),(5,36),(11,18),(17,9)]
  | 12 => [(2,48),(3,45),(5,72),(11,27),(17,18),(23,18),(29,18)]
  | 18 => [(2,144),(3,18),(5,108),(11,54),(17,36),(23,18),(29,9),(41,18),(47,18),(53,9)]
  | _ => []

def factorValue (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => x.1^x.2).prod

def admissibleDegrees : List ℕ := [2,4,6,12,18]
def exceptionalPrimes : List ℕ := [2,3,5,11,17,23,29,41,47,53]

theorem exact_constants (N : ℕ) (h : N∈admissibleDegrees) : heckeConstant N =
    (if N=2 then -1 else 1)*(factorValue (factorTable N) : ℤ) := by
  simp [admissibleDegrees] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem prime_of_product {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (prime : ∀ x∈fs, Nat.Prime x.1) (dv : p∣factorValue fs) : p ∈ fs.map Prod.fst := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa [factorValue] using dv)).elim
  | cons t ts ih =>
    rcases hp.dvd_mul.mp (show p∣t.1^t.2*factorValue ts by simpa [factorValue] using dv) with a | b
    · have e := (Nat.prime_dvd_prime_iff_eq hp (prime t (by simp))).mp (hp.dvd_of_dvd_pow a)
      simp [e]
    · exact List.mem_cons_of_mem _ (ih (fun x hx => prime x (by simp [hx])) b)

theorem prime_support {N p : ℕ} (level : N∈admissibleDegrees) (hp : p.Prime)
    (dv : (p:ℤ)∣heckeConstant N) : p∈exceptionalPrimes := by
  rw [exact_constants N level] at dv
  have pos : p∣factorValue (factorTable N) := by
    apply Int.natCast_dvd_natCast.mp
    split_ifs at dv <;> simpa using dv
  have data : (factorTable N).all (fun t => decide (Nat.Prime t.1))=true ∧
      ((factorTable N).map Prod.fst).all (fun q => decide (q∈exceptionalPrimes))=true := by
    simp [admissibleDegrees] at level
    rcases level with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have mem := prime_of_product hp _ (fun x hx => of_decide_eq_true (List.all_eq_true.mp data.1 x hx)) pos
  exact of_decide_eq_true (List.all_eq_true.mp data.2 p mem)

/-- The total-sum invariant written homogeneously, including the zero total. -/
def totalJ (n s : ℚ) := 110592*n^3*s^3/((s^3-n)^3*(9*n-s^3))

private theorem val_sub {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : x≠0) (hy : y≠0)
    (ne : padicValRat p x ≠ padicValRat p y) :
    x-y≠0 ∧ padicValRat p (x-y)=min (padicValRat p x) (padicValRat p y) := by
  have nz : x-y≠0 := fun t => ne (congrArg _ (sub_eq_zero.mp t))
  refine ⟨nz,?_⟩
  simpa only [sub_eq_add_neg,padicValRat.neg] using padicValRat.add_eq_min (p:=p)
    (q:=x) (r:= -y) (by simpa [sub_eq_add_neg] using nz) hx (neg_ne_zero.mpr hy)
    (by simpa using ne)

theorem totalJ_zero_or_positive {p : ℕ} [Fact p.Prime] (large : 3<p) (n s : ℚ)
    (hn : n≠0) (outside : ¬(3:ℤ)∣padicValRat p n) :
    totalJ n s=0 ∨ 0<padicValRat p (totalJ n s) := by
  by_cases hs : s=0
  · exact Or.inl (by simp [totalJ,hs])
  right
  have v3 : padicValRat p 3=0 := by
    rw [show (3:ℚ)=((3:ℤ):ℚ) by norm_num,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd]
    · rfl
    · intro dvd
      have := Int.natAbs_le_of_dvd_ne_zero dvd (by decide : (3:ℤ)≠0)
      have : p≤3 := by simpa using this
      omega
  have v9 : padicValRat p 9=0 := by rw [show (9:ℚ)=(3:ℚ)^2 by norm_num,padicValRat.pow,v3]; norm_num
  have vC : 0≤padicValRat p 110592 := by
    rw [show (110592:ℚ)=((110592:ℤ):ℚ) by norm_num,padicValRat.of_int]; positivity
  have s3 : s^3≠0 := pow_ne_zero _ hs
  have nine : 9*n≠0 := mul_ne_zero (by norm_num) hn
  have vn : padicValRat p (9*n)=padicValRat p n := by rw [padicValRat.mul (by norm_num) hn,v9,zero_add]
  have ne : padicValRat p (s^3)≠padicValRat p n := by
    rw [padicValRat.pow]; exact fun h => outside ⟨padicValRat p s,h.symm⟩
  obtain ⟨x,xv⟩ := val_sub s3 hn ne
  obtain ⟨y,yv⟩ := val_sub nine s3 (by rw [vn]; exact ne.symm)
  rw [vn,min_comm] at yv
  unfold totalJ
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) s3)
    (mul_ne_zero (pow_ne_zero _ x) y),padicValRat.mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) s3,
    padicValRat.mul (by norm_num) (pow_ne_zero _ hn),padicValRat.mul (pow_ne_zero _ x) y,
    padicValRat.pow (s^3-n),xv,yv,padicValRat.pow,padicValRat.pow]
  rw [padicValRat.pow] at ne
  norm_num at *
  omega

/-- Reducing any integral bivariate polynomial relation between two residue-zero
invariants forces the prime into the exact support computed above. -/
theorem local_polynomial_support {p N : ℕ} (hp : p.Prime) (level : N∈admissibleDegrees)
    (P : (ℤ[X])[X]) (constant : (P.coeff 0).coeff 0=heckeConstant N) {a b : ZMod p}
    (ha : a=0) (hb : b=0)
    (relation : P.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) a) b=0) :
    p∈exceptionalPrimes := by
  subst a; subst b
  rw [eval₂_at_zero] at relation
  change Polynomial.eval₂ (Int.castRingHom (ZMod p)) 0 (P.coeff 0)=0 at relation
  rw [eval₂_at_zero,constant] at relation
  exact prime_support level hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp relation)

end ThreeCubesResearch.EvenCyclicTotalConstants
#print axioms ThreeCubesResearch.EvenCyclicTotalConstants.prime_specializations
#print axioms ThreeCubesResearch.EvenCyclicTotalConstants.cubic_resultant
#print axioms ThreeCubesResearch.EvenCyclicTotalConstants.composite_resultants
#print axioms ThreeCubesResearch.EvenCyclicTotalConstants.exact_constants
#print axioms ThreeCubesResearch.EvenCyclicTotalConstants.prime_support
#print axioms ThreeCubesResearch.EvenCyclicTotalConstants.totalJ_zero_or_positive
#print axioms ThreeCubesResearch.EvenCyclicTotalConstants.local_polynomial_support
