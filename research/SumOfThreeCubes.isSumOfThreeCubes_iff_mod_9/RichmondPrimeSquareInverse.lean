import RichmondPrimeSquareCriterion

/-! Recover the leading prime from any integer point furnished by the
criterion. The divisor restriction applies independently to each point. -/
namespace ThreeCubesResearch.RichmondPrimeSquareInverse
open CubeDescentFamily FixedDenominatorPrimeDirection RichmondPrimeSquareCriterion

def index (n : ℤ) (R : Vector) := 3*D n*polar R (P n)-polar (P n) R

theorem root_polynomial (n : ℤ) (W : Vector) (s : ℤ) :
    total (point (base W) (from_offset (3*D n) (P n) W) s)-n=
      (3*D n*s-1)*(3*coefficient n W*s^2+3*second n W*s+(n+total W)) := by
  let d := 3*D n
  let V := from_offset d (P n) W
  let O := base W
  have src : total (old d O V)=n*d^3 := by dsimp [O,V];rw [offset_source];exact seed n
  have lc : leading n d O V=3*coefficient n W := by dsimp [d,O,V,coefficient];rw [old_three]
  have mc : middle n d O V=3*second n W := by
    dsimp [d,O,V,middle,constant,second,total,polar,base,from_offset,point];ring
  have nc : constant n O=n+total W := by dsimp [O,constant,base,total];ring
  exact (factorization n d O V src s).trans (by rw [lc,mc,nc])

theorem index_cube (n : ℤ) (R : Vector) (sol : total R=n) :
    total (fun i => P n i-3*D n*R i)=9*D n*index n R := by
  have src := seed n
  unfold index total polar at *
  linear_combination src-(3*D n)^3*sol

theorem direction_cube (n : ℤ) (W : Vector) :
    total (from_offset (3*D n) (P n) W)=9*D n*coefficient n W := by
  have src := seed n
  unfold from_offset point coefficient total polar at *
  linear_combination src

private theorem denominator_unit (n s : ℤ) : 1-3*D n*s≠0 := by
  intro h
  have h' : 3*(D n*s)=1 := by linear_combination -h
  omega

private theorem scaled (V : Vector) (t : ℤ) :
    total (fun i => t*V i)=t^3*total V := by unfold total;ring

private theorem multiplier (n s : ℤ) (R W : Vector)
    (eq : ∀i,P n i-3*D n*R i=(1-3*D n*s)*from_offset (3*D n) (P n) W i)
    (sol : total R=n) : index n R=(1-3*D n*s)^3*coefficient n W := by
  have e := index_cube n R sol
  rw [show (fun i => P n i-3*D n*R i)=_ from funext eq,scaled,direction_cube] at e
  apply mul_left_cancel₀ (show 9*D n≠0 from mul_ne_zero (by decide) (positive n).ne')
  linear_combination -e

def from_point (n : ℤ) := ∃ (R V : Vector) (s q : ℤ), total R=n ∧ Prime q ∧
    (∀i,P n i-3*D n*R i=(1-3*D n*s)*V i) ∧ index n R=(1-3*D n*s)^3*q

theorem criterion_iff (n : ℤ) : has_split_prime n ↔ from_point n := by
  constructor
  · rintro ⟨W,k,S,ck,hq,hs⟩
    obtain ⟨s,rs⟩ := PrimeQuadraticContent.integer_root 1 (coefficient n W) (second n W) k S
      (by decide) hq (one_dvd _) (one_dvd _) (by simpa using hs)
    simp only [one_mul] at rs
    let V := from_offset (3*D n) (P n) W
    let R := point (base W) V s
    have sol : total R=n := by
      apply sub_eq_zero.mp
      have h := root_polynomial n W s
      change total R-n=_ at h
      rw [←ck] at h
      linear_combination h+3*(3*D n*s-1)*rs
    have eq : ∀i,P n i-3*D n*R i=(1-3*D n*s)*V i := by
      intro i
      dsimp [R,V,point,base,from_offset]
      ring
    exact ⟨R,V,s,coefficient n W,sol,hq,eq,multiplier n s R W eq sol⟩
  · rintro ⟨R,V,s,q,sol,hq,eq,ind⟩
    let W : Vector := fun i => s*V i-R i
    have he : from_offset (3*D n) (P n) W=V := by
      funext i
      dsimp [from_offset,point,W]
      linear_combination eq i
    have hr : point (base W) V s=R := by funext i;dsimp [point,base,W];ring
    have h := root_polynomial n W s
    rw [he,hr,sol,sub_self] at h
    have dn : 3*D n*s-1≠0 := by intro v;exact denominator_unit n s (by linear_combination -v)
    have zero := (mul_eq_zero.mp h.symm).resolve_left dn
    have mi := multiplier n s R W (by rw [he];exact eq) sol
    have qc : coefficient n W=q := mul_left_cancel₀ (pow_ne_zero _ (denominator_unit n s)) (mi.symm.trans ind)
    refine ⟨W,-(q*s^2+second n W*s),2*q*s+second n W,?_,qc ▸ hq,?_⟩
    · rw [qc] at zero
      linear_combination -zero
    · rw [qc]
      ring


private theorem nat_prime_cube_unique {u v q r : ℕ} (hu : u≠0) (hv : v≠0)
    (hq : q.Prime) (hr : r.Prime) (eq : u^3*q=v^3*r) : q=r := by
  by_contra ne
  have h := congrArg (fun x:ℕ => x.factorization q) eq
  simp only [Nat.factorization_mul (pow_ne_zero 3 hu) hq.ne_zero,
    Nat.factorization_mul (pow_ne_zero 3 hv) hr.ne_zero,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hq.factorization_self] at h
  have z : r.factorization q=0 := by simp [hr.factorization,ne]
  rw [z] at h
  omega

theorem prime_unique {u v q r : ℤ} (hu : u≠0) (hv : v≠0) (hq : Prime q) (hr : Prime r)
    (eq : u^3*q=v^3*r) : q.natAbs=r.natAbs := by
  have h := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at h
  exact nat_prime_cube_unique (Int.natAbs_ne_zero.mpr hu) (Int.natAbs_ne_zero.mpr hv)
    (Int.prime_iff_natAbs_prime.mp hq) (Int.prime_iff_natAbs_prime.mp hr) h

theorem index_even (n : ℤ) (R : Vector) : (2:ℤ)∣index n R := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have d : ((3*D n:ℤ):ZMod 2)=1 := by
    unfold D
    push_cast
    generalize (n:ZMod 2)=v
    revert v
    decide
  have each (x : ℤ) : (x:ZMod 2)^2=(x:ZMod 2) := by generalize (x:ZMod 2)=v;revert v;decide
  unfold index polar
  push_cast at d ⊢
  rw [d]
  simp only [each,one_mul]
  ring

theorem even_multiplier {n s q : ℤ} {R : Vector} (odd : ¬(2:ℤ)∣q)
    (h : index n R=(1-3*D n*s)^3*q) : (2:ℤ)∣1-3*D n*s := by
  have e := index_even n R
  rw [h] at e
  exact Int.prime_two.dvd_of_dvd_pow ((Int.prime_two.dvd_mul.mp e).resolve_right odd)

#print axioms prime_unique
#print axioms even_multiplier

#print axioms criterion_iff
#print axioms index_cube
end ThreeCubesResearch.RichmondPrimeSquareInverse
